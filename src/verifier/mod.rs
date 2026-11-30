mod driver;

use crate::wide::avx512ifma::ChunkScratch;
use core::mem::MaybeUninit;

/// SIMD-0376 Ed25519 verifier. Reuse it across batches to reuse the scratch
/// space for the eight-lane point tables.
#[derive(Debug)]
pub struct Verifier {
    scratch: Box<MaybeUninit<ChunkScratch>>,
}

impl Default for Verifier {
    fn default() -> Self {
        Self::new()
    }
}

impl Verifier {
    /// Allocate scratch space for one SIMD chunk.
    pub fn new() -> Self {
        Self {
            scratch: Box::new_uninit(),
        }
    }
}
