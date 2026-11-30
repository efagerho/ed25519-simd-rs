mod support;

use curve25519::ed_sigs::VerificationKeyBytes;
use ed25519_simd::{Verifier, VerifyInput};
use rand::{RngCore, SeedableRng, rngs::StdRng};
use support::{Case, signing_key_from_index, simd0376_reference, verify_batch};

#[test]
fn block_sorted_batch_shapes_match_solana_ed25519() {
    let regular = [
        1usize, 2048, 64, 1024, 2, 1536, 128, 4096, 3, 512, 65, 2047, 4, 256, 112, 3072, 5, 1025,
        63, 2048, 6, 768, 127, 4095, 7, 1537, 48, 1024, 8, 511, 113, 2048, 9, 4096, 64, 1023, 10,
        256, 129, 3071,
    ];
    let tail = [
        1usize, 2048, 64, 1024, 2, 1536, 128, 4096, 3, 512, 65, 2047, 4, 256, 112, 3072, 5,
    ];
    let long = [
        1usize, 8111, 128, 8112, 4096, 8113, 8191, 8192, 8193, 9000, 16384, 127, 65, 12288, 2048,
        10000, 63, 20000, 112, 24576, 113, 32768, 1024, 12000,
    ];
    let profiles: [(&str, &[usize], u64); 3] = [
        ("regular", &regular, 0xb0cc_0000),
        ("17-element tail", &tail, 0xba7c_0000),
        ("long messages", &long, 0xb0c0_0000),
    ];

    for (name, lengths, seed) in profiles {
        let mut cases = Vec::with_capacity(lengths.len());
        for (idx, &len) in lengths.iter().enumerate() {
            let mut message = vec![0u8; len];
            fill_message(&mut message, seed + idx as u64);
            let signing_key = signing_key_from_index(seed + 0x10000 + idx as u64);
            let public_key = <[u8; 32]>::from(VerificationKeyBytes::from(&signing_key));
            let mut signature = signing_key.sign(&message).to_bytes();
            if idx % 6 == 4 {
                signature[(idx * 7) % 64] ^= 0x20;
            }
            cases.push(Case {
                public_key,
                signature,
                message,
            });
        }

        let inputs: Vec<VerifyInput<'_>> = cases.iter().map(Case::input).collect();
        let expected: Vec<bool> = inputs
            .iter()
            .map(|input| simd0376_reference(input.public_key, input.signature, input.message))
            .collect();

        assert_eq!(verify_batch(&inputs), expected, "{name}");
    }
}

#[test]
fn each_lane_failure_is_isolated_across_small_batches() {
    let mut verifier = Verifier::new();
    let empty: [VerifyInput<'_>; 0] = [];
    let mut empty_out: [bool; 0] = [];
    verifier.verify_batch(&empty, &mut empty_out);

    for size in 1..=32 {
        let base = valid_cases(size);
        for bad_lane in 0..size {
            let mut cases = base.clone();
            cases[bad_lane].signature[40] ^= 1;
            let inputs: Vec<VerifyInput<'_>> = cases.iter().map(Case::input).collect();
            let mut out = vec![false; size];

            verifier.verify_batch(&inputs, &mut out);

            for (lane, &accepted) in out.iter().enumerate() {
                assert_eq!(
                    accepted,
                    lane != bad_lane,
                    "size={size} bad_lane={bad_lane} lane={lane}"
                );
            }
        }
    }
}

fn valid_cases(size: usize) -> Vec<Case> {
    let mut cases = Vec::with_capacity(size);
    for lane in 0..size {
        let mut message = vec![0u8; 33];
        fill_message(&mut message, (size * 257 + lane) as u64);
        let signing_key = signing_key_from_index(0x7a11_0000 + size as u64 * 64 + lane as u64);
        let public_key = <[u8; 32]>::from(VerificationKeyBytes::from(&signing_key));
        let signature = signing_key.sign(&message).to_bytes();
        cases.push(Case {
            public_key,
            signature,
            message,
        });
    }
    cases
}

fn fill_message(message: &mut [u8], seed: u64) {
    StdRng::seed_from_u64(seed ^ 0x9e37_79b9_7f4a_7c15).fill_bytes(message);
}

#[test]
fn reused_verifier_rechecks_keys_and_scalars_in_every_lane() {
    let cases = valid_cases(8);
    let inputs: Vec<_> = cases.iter().map(Case::input).collect();
    let mut rejected = inputs.clone();
    for (lane, input) in rejected.iter_mut().enumerate() {
        if lane % 2 == 0 {
            // y = 2 has no Edwards x.
            input.public_key = [0; 32];
            input.public_key[0] = 2;
        } else {
            input.signature[32..].fill(0xff);
        }
    }

    let mut verifier = Verifier::new();
    let mut out = [false; 8];
    verifier.verify_batch(&inputs, &mut out);
    assert_eq!(out, [true; 8]);
    verifier.verify_batch(&rejected, &mut out);
    assert_eq!(out, [false; 8]);
    verifier.verify_batch(&inputs, &mut out);
    assert_eq!(out, [true; 8]);
}

#[test]
fn rejected_lane_preserves_neighboring_challenge_lengths() {
    let key = signing_key_from_index(0x512);
    let long = [0x5a; 4096];
    let signed = VerifyInput {
        public_key: VerificationKeyBytes::from(&key).into(),
        signature: key.sign(&long).to_bytes(),
        message: &long,
    };
    let empty_signature = key.sign(b"").to_bytes();
    let mut verifier = Verifier::new();
    for rejected in 0..8 {
        let mut inputs = [signed; 8];
        inputs[rejected].signature[32..].fill(0xff);
        let neighbor = (rejected + 1) % 8;
        // This signature would pass if the rejected lane's zero length
        // were applied to its eligible neighbor.
        inputs[neighbor].signature = empty_signature;
        let mut out = [true; 8];
        verifier.verify_batch(&inputs, &mut out);
        assert_eq!(
            out,
            core::array::from_fn(|i| i != rejected && i != neighbor)
        );
    }
}

#[test]
fn scatter_across_sorted_chunks_and_a_tail() {
    // Give each group of eight a distinct SHA-512 block count.
    let mut cases = Vec::new();
    for i in 0..27 {
        let key = signing_key_from_index(0x2150 + i as u64);
        let message = vec![i as u8; 1 + 128 * (i / 8)];
        let mut public_key = <[u8; 32]>::from(VerificationKeyBytes::from(&key));
        let mut signature = key.sign(&message).to_bytes();
        if matches!(i, 1 | 2 | 9 | 11 | 17 | 19 | 24 | 25) {
            // Both encodings represent the identity under permissive decoding.
            public_key = [0; 32];
            public_key[0] = 1;
            signature = [0; 64];
            signature[..32].fill(0xff);
            signature[0] = 0xee;
        }
        match i {
            2 | 11 | 19 | 25 => signature[32..].fill(0xff), // S >= L
            6 | 12 | 16 => signature[32] ^= 1,              // wrong equation
            5 | 14 | 20 => {
                // y = 2 has no Edwards x
                signature[..32].fill(0);
                signature[0] = 2;
            }
            _ => {}
        }
        cases.push(Case {
            public_key,
            signature,
            message,
        });
    }
    // Interleave the groups in caller order so scatter indices are nonconsecutive.
    let inputs: Vec<_> = (0..27).map(|i| cases[(i * 8) % 27].input()).collect();
    let expected: Vec<_> = inputs
        .iter()
        .map(|v| simd0376_reference(v.public_key, v.signature, v.message))
        .collect();
    let mut out: Vec<_> = expected.iter().map(|v| !v).collect();
    Verifier::new().verify_batch(&inputs, &mut out);
    assert_eq!(out, expected);
}

#[test]
fn rejects_identity_keys_across_chunks() {
    let mut cases = valid_cases(67);
    let mut identity = [0; 32];
    identity[0] = 1;
    let mut base = [0x66; 32];
    base[0] = 0x58;
    let mut negative_base = base;
    negative_base[31] |= 0x80;
    // Reject the identity even where the cofactored equation holds.
    for (i, r, s) in [
        (8, negative_base, 1),
        (16, [0; 32], 0),
        (39, base, 1),
        (48, negative_base, 1),
        (62, [0; 32], 0),
        (63, negative_base, 1),
        (66, negative_base, 1),
    ] {
        let case = &mut cases[i];
        case.public_key = identity;
        case.signature = [0; 64];
        case.signature[..32].copy_from_slice(&r);
        case.signature[32] = s;
        assert!(!simd0376_reference(identity, case.signature, &case.message));
    }

    let mut verifier = Verifier::new();
    let inputs: Vec<_> = cases.iter().map(Case::input).collect();
    let expected: Vec<_> = inputs
        .iter()
        .map(|v| simd0376_reference(v.public_key, v.signature, v.message))
        .collect();
    for n in [8, 16, 24, 32, 56, 63, 64, 67] {
        let mut out: Vec<_> = expected[..n].iter().map(|v| !v).collect();
        verifier.verify_batch(&inputs[..n], &mut out);
        assert_eq!(out, expected[..n], "batch of {n}");
    }
}
