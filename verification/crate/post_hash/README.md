# Shared post-hash proof code

The cofactored scorer uses the scalar-to-ladder handoff. Chunk preparation uses the lane layout to interpret the paired point decoder’s output. [Scorer](../zip215/README.md) · [Preparation](../prepare_chunk/README.md)

| Definition | What to audit |
| --- | --- |
| [Staging.v](Staging.v) | Compare the symbolic SysV arguments and register clobbers with the two callees. The ladder's final argument requests extended coordinates. |
| [Product.v](Product.v) | Follow the same 512 signed digest-digit bytes from the reducer's checked return to the ladder's checked run. The point formula reads s from the other digit input and the challenge from the original digest words. |
| [Lanes.v](Lanes.v) | Check that each point occupies twenty eight-lane vector rows in X, Y, Z, T order and that chunk zero uses the low mask byte. |

The [audit builder](build.py) imports linked callee certificates, compares
their retained sources and ELF symbol extents, and compiles the shared Coq
modules in the ZIP-215 audit.
