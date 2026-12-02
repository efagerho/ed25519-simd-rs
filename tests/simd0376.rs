//! Published transaction signature vectors from the SIMD-0376 Test Vectors section.
//! <https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0376-verify-strict.md#test-vectors>
mod support;

use ed25519_simd::VerifyInput;
use support::{hex_array, verify_batch};

#[test]
fn canonical_and_mixed_order_signatures_pass() {
    let a = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a";
    let r = "378f3448cf68fc54d977c7367d4ef248fd05c1384bc8ab8c90ec3011e3d2cadb";
    let cases = [
        (
            a,
            r,
            "237f8b8042af663b4ad84d04d78aead91668aa243c2598027763ec74312bce0c",
        ),
        (
            "9158312a9a8d6e3b34c891d6d61444f8b8211c5117ebad15bdb0bd68b07e0245",
            r,
            "ff5bd16bfb12ff7df68015870ff0d9f68fbabb71e811a6b700efa72f1e84cb08",
        ),
        (
            a,
            "d6e69141a5921217a696a5ed42292ed014a1ab5e7a982268f0d0716da8d05a55",
            "d51b3303a858f99f17e0418ae47d4198787740e3d2b0bc56a6a7f6d77aeb170a",
        ),
        (
            "ad38a8f0b22ab7ca46ecee7bbef12b5f336c182652fac34392f859dbd9666a7d",
            "b670cbb7309703ab268838c982b10db702fa3ec7b43754736f13cfee1c2d3524",
            "3388c63463dd67693a6aa65c3c9153254f23fe91a9d8089ee619a9d7b1c90201",
        ),
    ];
    let inputs = cases.map(|(a, r, s)| VerifyInput {
        public_key: hex_array(a),
        signature: hex_array(&format!("{r}{s}")),
        message: b"SIMD-0376",
    });
    assert_eq!(verify_batch(&inputs), [true; 4]);
}

#[test]
fn all_196_small_order_pairs_fail() {
    let points = [
        "0000000000000000000000000000000000000000000000000000000000000000",
        "0000000000000000000000000000000000000000000000000000000000000080",
        "0100000000000000000000000000000000000000000000000000000000000000",
        "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
        "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
        "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
        "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
        "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
        "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
        "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
        "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "0100000000000000000000000000000000000000000000000000000000000080",
        "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    ]
    .map(hex_array::<32>);
    let mut inputs = Vec::new();
    for a in points {
        for r in points {
            let mut signature = [0; 64];
            signature[..32].copy_from_slice(&r);
            inputs.push(VerifyInput {
                public_key: a,
                signature,
                message: b"SIMD-0376",
            });
        }
    }
    assert_eq!(verify_batch(&inputs), [false; 196]);
}
