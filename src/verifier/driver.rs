use super::Verifier;
use crate::batch::{BatchInput, with_batch_inputs};
use crate::edwards::{BASEPOINT_TABLE, BasepointTableEntries, IDENTITY_TABLE, PointTable};
use crate::input::VerifyInput;
use crate::wide::avx512ifma::ChunkScratch;

unsafe extern "C" {
    fn ed25519_simd_verify_batch(
        rows: *mut BatchInput<'_>,
        count: usize,
        out: *mut bool,
        scratch: *mut ChunkScratch,
        identity: &PointTable,
        base: &BasepointTableEntries,
    ) -> u32;
}

impl Verifier {
    /// Verify a batch and write one boolean result per input. `out[i]` is
    /// `true` iff `inputs[i]`'s signature is valid for its `(public_key, message)`.
    ///
    /// # Panics
    ///
    /// Panics if `inputs.len() != out.len()`.
    pub fn verify_batch(&mut self, inputs: &[VerifyInput<'_>], out: &mut [bool]) {
        assert_eq!(inputs.len(), out.len());
        let ok = with_batch_inputs(inputs, |rows| {
            // SAFETY: every row borrows a live input and names one distinct
            // output position. The descriptor array is exclusive and writable.
            // Scratch is aligned and disjoint from the descriptors, inputs and
            // output. Each output store writes a canonical bool byte.
            unsafe {
                ed25519_simd_verify_batch(
                    rows.as_mut_ptr(),
                    rows.len(),
                    out.as_mut_ptr(),
                    self.scratch.as_mut_ptr(),
                    &IDENTITY_TABLE,
                    &BASEPOINT_TABLE,
                )
            }
        });
        assert_eq!(ok, 1, "invalid verification output positions");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::GuardedPage;
    use curve25519::ed_sigs::{SigningKey, VerificationKeyBytes};

    #[test]
    fn rejected_points_skip_message_reads_and_only_redirect_the_signature() {
        let key = SigningKey::from([29; 32]);
        let public_key: [u8; 32] = VerificationKeyBytes::from(&key).into();
        let signed = key.sign(b"admitted").to_bytes();
        let original = GuardedPage::new();
        let storage = original.buffer(2 * 32 + 2 * 64 + 8, true);
        // Keep every borrowed byte read-only. The invalid message pointer is
        // on the following inaccessible page, even in a partially live chunk.
        unsafe {
            storage.copy_from_nonoverlapping(public_key.as_ptr(), 32);
            storage.add(32).write_bytes(0, 32);
            storage
                .add(64)
                .copy_from_nonoverlapping(signed.as_ptr(), 64);
            storage
                .add(128)
                .copy_from_nonoverlapping(signed.as_ptr(), 64);
            storage.add(128).write_bytes(0, 32);
            storage
                .add(192)
                .copy_from_nonoverlapping(b"admitted".as_ptr(), 8);
        }
        original.read_only();
        let addr = storage as usize;
        // Same five-word layout as BatchInput, also checked in batch.rs.
        let live = [addr, addr + 64, addr + 192, 8, 2];
        let weak_key = [addr + 32, addr + 64, addr + 200, 64, 0];
        let weak_r = [addr, addr + 128, addr + 200, 64, 1];
        let mut rows = [live, weak_key, weak_r];
        let mut out = [true; 3];
        let mut scratch = Box::<ChunkScratch>::new_uninit();
        let status = unsafe {
            ed25519_simd_verify_batch(
                rows.as_mut_ptr().cast(),
                rows.len(),
                out.as_mut_ptr(),
                scratch.as_mut_ptr(),
                &IDENTITY_TABLE,
                &BASEPOINT_TABLE,
            )
        };
        assert_eq!(status, 1);
        assert_eq!(out, [false, false, true]);
        let sentinel = rows[1][1];
        assert_eq!(
            unsafe { core::slice::from_raw_parts(sentinel as *const u8, 64) },
            &[0xff; 64]
        );
        let mut expected = [live, weak_key, weak_r];
        expected[1][1] = sentinel;
        expected[2][1] = sentinel;
        assert_eq!(rows, expected);
    }

    #[test]
    fn native_batch_respects_record_and_output_extents() {
        let key = SigningKey::from([17; 32]);
        let message = b"batch entry";
        let signed = VerifyInput {
            public_key: VerificationKeyBytes::from(&key).into(),
            signature: key.sign(message).to_bytes(),
            message,
        };
        let inputs: [VerifyInput; 17] = core::array::from_fn(|i| {
            let mut input = signed;
            if (8..16).contains(&i) || i % 3 == 0 {
                input.signature[32..].fill(0xff);
            }
            input
        });
        let mut scratch = Box::<ChunkScratch>::new_uninit();

        for count in 0..=inputs.len() {
            with_batch_inputs(&inputs[..count], |rows| {
                for end in [false, true] {
                    let records = GuardedPage::new();
                    let output = GuardedPage::new();
                    let src = records.buffer(size_of_val(rows), end).cast::<BatchInput>();
                    let dst = output.buffer(count, end);
                    // Reverse the records so scoring must respect each original index.
                    for (i, row) in rows.iter().rev().enumerate() {
                        unsafe { src.add(i).write(*row) };
                    }

                    let mut call = |len, out: *mut u8| unsafe {
                        ed25519_simd_verify_batch(
                            src,
                            len,
                            out.cast(),
                            scratch.as_mut_ptr(),
                            &IDENTITY_TABLE,
                            &BASEPOINT_TABLE,
                        )
                    };
                    // At the upper boundary an empty call gets guard-page pointers.
                    unsafe { dst.write_bytes(0xa5, count) };
                    assert_eq!(call(count, dst), 1);
                    for (i, input) in inputs[..count].iter().enumerate() {
                        assert_eq!(
                            unsafe { dst.add(i).read() },
                            u8::from(input.signature == signed.signature)
                        );
                    }

                    // The first reversed record names count-1. With a single
                    // output byte it must fail both the decoded and rejection paths.
                    if count >= 2 {
                        let single = output.buffer(1, true);
                        unsafe { single.write(0xa5) };
                        assert_eq!(call(1, single), 0);
                        assert_eq!(unsafe { single.read() }, 0xa5);
                    }
                }
            });
        }
    }
}

#[cfg(test)]
mod point_admission_tests {
    use crate::test_support::GuardedPage;
    use curve25519::edwards::CompressedEdwardsY;

    unsafe extern "C" {
        fn ed25519_simd_admissible_point(point: *const u8) -> u32;
    }

    #[test]
    fn point_admission_matches_independent_decoding_at_boundaries() {
        let pages = [GuardedPage::new(), GuardedPage::new()];
        let check = |bytes: [u8; 32]| {
            // The wire screen runs alongside a separate curve-membership check.
            if let Some(p) = CompressedEdwardsY(bytes).decompress() {
                let expected = p.compress().to_bytes() == bytes && !p.is_small_order();
                for (end, page) in pages.iter().enumerate() {
                    let ptr = page.buffer(32, end != 0);
                    unsafe {
                        ptr.copy_from_nonoverlapping(bytes.as_ptr(), 32);
                        assert_eq!(
                            ed25519_simd_admissible_point(ptr),
                            u32::from(expected),
                            "{bytes:02x?}"
                        );
                    }
                }
            }
        };

        for sign in [0, 0x80] {
            for low in 0..=255 {
                let mut small = [0; 32];
                small[0] = low;
                small[31] = sign;
                check(small);
                let mut high = [0xff; 32];
                high[0] = low;
                high[31] = 0x7f | sign;
                check(high);
            }
        }
        for point in curve25519::constants::EIGHT_TORSION {
            let raw = point.compress().to_bytes();
            check(raw);
            for bit in 0..256 {
                let mut neighbor = raw;
                neighbor[bit / 8] ^= 1 << (bit % 8);
                check(neighbor);
            }
        }
    }
}
