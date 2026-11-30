//! Plain profiling harness for the SIMD-0376 verifier.
//! Build: `cargo bench --bench cold_profile_zip215 --no-run`

#[path = "support/profile.rs"]
pub mod profile;

fn main() {
    profile::run();
}
