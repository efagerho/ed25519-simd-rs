// SysV AMD64: (BatchInput *rows, usize count, bool *out, ChunkScratch *scratch,
//              PointTable *identity, BasepointTableEntries *base).
// Rows are in processing order. Each names a readable key, signature, message
// and its original output index. The output has count bytes and scratch is
// 64-byte aligned. Both must be disjoint from each other and all inputs.
// Return 1 on completion (including an empty batch), 0 on a bad output index.
//
// Preparation and scoring both take eight table pointers as the first ABI field.
// Reuse those pointers in place after saving the validity bytes.
.equ .Lvb_digest,   0                 // 512 bytes, word-major
.equ .Lvb_keys,     512               // ChunkInputs: keys, then signatures
.equ .Lvb_sigs,     576
.equ .Lvb_messages, 640
.equ .Lvb_lengths,  704
.equ .Lvb_tables,   768               // PreparedLanes, then post-hash Inputs
.equ .Lvb_lanes,    856               // scatter metadata: eligible, indices, active
.equ .Lvb_indices,  .Lvb_lanes + 8
.equ .Lvb_active,   .Lvb_lanes + 72
.equ .Lvb_identity, 936
.equ .Lvb_base,     944
.equ .Lvb_frame,    960

.pushsection .text.ed25519_simd_zip215_verify_batch,"ax",@progbits
.p2align 4
.globl ed25519_simd_zip215_verify_batch
.hidden ed25519_simd_zip215_verify_batch
.type ed25519_simd_zip215_verify_batch,@function
ed25519_simd_zip215_verify_batch:
    test rsi, rsi
    jz .Lvb_empty
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, .Lvb_frame               // 16-byte aligned at each call
    mov rbx, rdi                      // next row
    mov r12, rsi                      // remaining
    mov r13, rsi                      // total output length
    mov r14, rdx                      // output bytes
    mov r15, rcx                      // reusable chunk scratch
    mov [rsp + .Lvb_identity], r8
    mov [rsp + .Lvb_base], r9
.Lvb_chunk:
    cmp r12, 8
    jb .Lvb_tail
    mov qword ptr [rsp + .Lvb_active], 8
    sub r12, 8
.Lvb_stage:
    // Each half-register holds one row's key, signature, message and length.
    vmovdqu ymm0, [rbx + 40*0]
    vmovdqu ymm1, [rbx + 40*1]
    vmovdqu ymm2, [rbx + 40*4]
    vmovdqu ymm3, [rbx + 40*5]
    vinserti64x4 zmm0, zmm0, [rbx + 40*2], 1
    vinserti64x4 zmm1, zmm1, [rbx + 40*3], 1
    vinserti64x4 zmm2, zmm2, [rbx + 40*6], 1
    vinserti64x4 zmm3, zmm3, [rbx + 40*7], 1
    // Interleave adjacent rows, then select the four even or odd 128-bit pairs.
    vpunpcklqdq zmm4, zmm0, zmm1
    vpunpckhqdq zmm5, zmm0, zmm1
    vpunpcklqdq zmm6, zmm2, zmm3
    vpunpckhqdq zmm7, zmm2, zmm3
    vshufi64x2 zmm0, zmm4, zmm6, 0x88
    vshufi64x2 zmm1, zmm5, zmm7, 0x88
    vshufi64x2 zmm2, zmm4, zmm6, 0xdd
    vshufi64x2 zmm3, zmm5, zmm7, 0xdd
    vmovdqu64 [rsp + .Lvb_keys], zmm0
    vmovdqu64 [rsp + .Lvb_sigs], zmm1
    vmovdqu64 [rsp + .Lvb_messages], zmm2
    vmovdqu64 [rsp + .Lvb_lengths], zmm3
.irp i,0,1,2,3,4,5,6,7
    mov rax, [rbx + 40*\i + 32]
    mov [rsp + .Lvb_indices + 8*\i], rax
.endr
    add rbx, 320
    mov rdi, r15
    lea rsi, [rsp + .Lvb_keys]
    mov rdx, [rsp + .Lvb_identity]
    lea rcx, [rsp + .Lvb_tables]
    call ed25519_simd_prepare_chunk
    test eax, eax
    jz .Lvb_reject

    // Scatter always rejects ineligible lanes. Hash an empty message in
    // those lanes so they cannot extend the SIMD hash loop.
    vpmovzxbq zmm0, qword ptr [rsp + .Lvb_tables + 64]
    vptestmq k1, zmm0, zmm0
    vmovdqu64 zmm0{k1}{z}, [rsp + .Lvb_lengths]
    vmovdqu64 [rsp + .Lvb_lengths], zmm0
    lea rdi, [rsp + .Lvb_digest]
    lea rsi, [r15 + 256]              // original R encodings
    mov rdx, r15                      // original key encodings
    lea rcx, [rsp + .Lvb_messages]
    lea r8, [rsp + .Lvb_lengths]
    call ed25519_simd_sha512_challenge

    lea rdi, [rsp + .Lvb_tables]
    mov rax, [rdi + 64]
    mov [rsp + .Lvb_lanes], rax
    movzx edx, byte ptr [rdi + 72]    // R-valid mask
    mov rax, [rsp + .Lvb_base]
    mov [rdi + 64], rax
    lea rax, [r15 + 512]              // signed S digits
    mov [rdi + 72], rax
    lea rax, [rsp + .Lvb_digest]
    mov [rdi + 80], rax
    lea rsi, [r15 + 2304]             // decoded affine R
    lea rcx, [rsp + .Lvb_lanes]
    mov r8, r14
    mov r9, r13
    call ed25519_simd_zip215_decoded
    jmp .Lvb_next

.Lvb_reject:
    // Preparation may have left partial outputs. Scatter zeros using only
    // the indices and active count recorded before preparation.
    mov qword ptr [rsp + .Lvb_lanes], 0
    lea rdi, [rsp + .Lvb_lanes]
    mov rsi, r14
    mov rdx, r13
    xor eax, eax
    call ed25519_simd_zip215_scatter
.Lvb_next:
    test eax, eax
    jz .Lvb_done
    test r12, r12
    jnz .Lvb_chunk
.Lvb_done:
    add rsp, .Lvb_frame
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    ret
.Lvb_empty:
    mov eax, 1
    ret
.Lvb_tail:
    // Pad the last chunk to eight rows, repeating the last live record.
    // The digest buffer is free until the call to SHA-512.
    mov [rsp + .Lvb_active], r12
    mov rsi, rbx
    lea rax, [r12 + 4*r12]
    lea rdi, [rbx + 8*rax - 40]
    lea rbx, [rsp + .Lvb_digest]
    xor r12d, r12d
    xor ecx, ecx
.Lvb_pad:
    vmovdqu ymm0, [rsi]
    mov rax, [rsi + 32]
    vmovdqu [rbx + rcx], ymm0
    mov [rbx + rcx + 32], rax
    lea rax, [rsi + 40]
    cmp rsi, rdi
    cmovb rsi, rax
    add ecx, 40
    cmp ecx, 320
    jne .Lvb_pad
    jmp .Lvb_stage
.size ed25519_simd_zip215_verify_batch,.-ed25519_simd_zip215_verify_batch
.popsection

// The caller owns a temporary array of descriptors in processing order. The
// pointed-to keys, signatures and messages remain read-only. Clear rejected
// lanes before scalar preparation by selecting a signature with S >= L. The
// cofactored kernel then uses its ordinary scalar rejection and scatter path.
.pushsection .text.ed25519_simd_verify_batch,"ax",@progbits
.p2align 4
.globl ed25519_simd_verify_batch
.hidden ed25519_simd_verify_batch
.type ed25519_simd_verify_batch,@function
ed25519_simd_verify_batch:
    test rsi, rsi
    jz .Lstrict_batch
    push rdi                        // rows, restored for the tail call
    push rdx                        // output
    sub rsp, 8                      // SysV call alignment
    mov r10, rdi                    // point classifier preserves R10 and R11
    mov r11, rsi
.Lstrict_row:
    mov rdi, [r10]
    call ed25519_simd_admissible_point
    test eax, eax
    jz .Lstrict_reject
    mov rdi, [r10 + 8]
    call ed25519_simd_admissible_point
    test eax, eax
    jnz .Lstrict_next
.Lstrict_reject:
    lea rax, [rip + .Lstrict_invalid_signature]
    mov [r10 + 8], rax
.Lstrict_next:
    add r10, 40
    dec r11
    jnz .Lstrict_row
    add rsp, 8
    pop rdx
    pop rdi
.Lstrict_batch:
    jmp ed25519_simd_zip215_verify_batch
.Lstrict_invalid_signature:
    .fill 64, 1, 0xff
.size ed25519_simd_verify_batch,.-ed25519_simd_verify_batch
.popsection

// RDI reads exactly one point encoding. The decoder in the batch kernel
// establishes curve membership. Among decodable points, the forbidden y
// values are 0, 1, y8, p-y8, and p-1 or above. Both signs have the same order.
.pushsection .text.ed25519_simd_admissible_point,"ax",@progbits
.p2align 4
.globl ed25519_simd_admissible_point
.hidden ed25519_simd_admissible_point
.type ed25519_simd_admissible_point,@function
ed25519_simd_admissible_point:
    // Word 1 distinguishes the four exceptional patterns on most inputs.
    mov rdx, [rdi + 8]
    test rdx, rdx
    je .Lstrict_low
    cmp rdx, -1
    je .Lstrict_high
    movabs rax, 0xf098eff289f4c345
    cmp rdx, rax
    je .Lstrict_order8a
    movabs rax, 0x0f67100d760b3cba
    cmp rdx, rax
    je .Lstrict_order8b
.Lstrict_yes:
    mov eax, 1
    ret

// Word 3 includes the x sign. Doubling it discards exactly that bit.
.Lstrict_low:
    cmp qword ptr [rdi], 1
    ja .Lstrict_yes
    cmp qword ptr [rdi + 16], 0
    jne .Lstrict_yes
    mov rax, [rdi + 24]
    shl rax, 1
    jne .Lstrict_yes
.Lstrict_no:
    xor eax, eax
    ret
.Lstrict_high:
    cmp qword ptr [rdi], -20
    jb .Lstrict_yes
    cmp qword ptr [rdi + 16], -1
    jne .Lstrict_yes
    mov rax, [rdi + 24]
    shl rax, 1
    cmp rax, -2
    je .Lstrict_no
    jmp .Lstrict_yes

.macro order8_rest lo, mid, hi
    movabs rax, \lo
    cmp rax, [rdi]
    jne .Lstrict_yes
    movabs rax, \mid
    cmp rax, [rdi + 16]
    jne .Lstrict_yes
    mov rax, [rdi + 24]
    shl rax, 1
    movabs rdx, (\hi << 1)
    cmp rax, rdx
    je .Lstrict_no
    jmp .Lstrict_yes
.endm
.Lstrict_order8a:
    order8_rest 0xb027b2c28f95e826, 0x3933c6d305acdfd5, 0x05fc536d880238b1
.Lstrict_order8b:
    order8_rest 0x4fd84d3d706a17c7, 0xc6cc392cfa53202a, 0x7a03ac9277fdc74e
.purgem order8_rest
.size ed25519_simd_admissible_point,.-ed25519_simd_admissible_point
.popsection
