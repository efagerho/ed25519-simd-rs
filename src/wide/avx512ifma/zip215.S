// SysV AMD64. Inputs contains eight table pointers, the affine base table,
// the lane-major S digits and eight SHA-512 digest word rows. All scalars
// and indices are public. The decoded entry returns 1 on success or 0 for
// invalid scatter metadata. Stack scratch and output must be disjoint from
// all input buffers. See verify_batch.S for the input and scatter records.

.pushsection .text.ed25519_simd_zip215_candidate,"ax",@progbits
.p2align 4

// RDI = aligned WidePoint output, RSI = borrowed Inputs.
.type ed25519_simd_zip215_candidate,@function
ed25519_simd_zip215_candidate:
    push rbx
    push r12
    sub rsp, 520                        // 512 digit bytes, 16-byte call alignment
    mov rbx, rdi
    mov r12, rsi
    mov rdi, rsp
    mov rsi, [r12 + 80]
    call ed25519_simd_digest_to_radix16
    mov rdi, rbx
    mov rsi, r12
    mov rdx, [r12 + 64]
    mov rcx, [r12 + 72]
    mov r8, rsp
    mov r9d, 1                         // the torsion check consumes T
    call ed25519_simd_mul_s_base_minus_k_public
    add rsp, 520
    pop r12
    pop rbx
    ret

.size ed25519_simd_zip215_candidate,.-ed25519_simd_zip215_candidate
.popsection

.pushsection .text.ed25519_simd_zip215_scatter,"ax",@progbits
.p2align 4
// EAX holds the cofactored acceptance mask. RDI = lane metadata, RSI = output, RDX = length.
// Write exactly the active lanes. In particular, repeated indices used to
// pad the last SIMD chunk cannot overwrite a real signature's result.
.type ed25519_simd_zip215_scatter,@function
ed25519_simd_zip215_scatter:
    mov rcx, [rdi + 72]
    cmp rcx, 8
    ja .Lzip_bad
    xor r8d, r8d
    test rcx, rcx
    jz .Lzip_ok
.Lzip_lane:
    mov r9, [rdi + 8 + 8*r8]
    cmp r9, rdx
    jae .Lzip_bad
    mov r10b, [rdi + r8]               // eligibility byte is 0 or 1
    and r10b, al
    mov [rsi + r9], r10b
    shr eax, 1
    inc r8
    cmp r8, rcx
    jb .Lzip_lane
.Lzip_ok:
    mov eax, 1
    ret
.Lzip_bad:
    xor eax, eax
    ret

.size ed25519_simd_zip215_scatter,.-ed25519_simd_zip215_scatter
.popsection

.pushsection .text.ed25519_simd_zip215_decoded,"ax",@progbits
// (Inputs, decoded affine R, R-valid mask, lane metadata, output, length).
.p2align 4
.globl ed25519_simd_zip215_decoded
.hidden ed25519_simd_zip215_decoded
.type ed25519_simd_zip215_decoded,@function
ed25519_simd_zip215_decoded:
    push rbp
    mov rbp, rsp
    push rbx
    push r12
    push r13
    push r14
    push r15
    and rsp, -64
    sub rsp, 1280
    mov rbx, rsi
    movzx r12d, dl
    mov r13, rcx
    mov r14, r8
    mov r15, r9
    mov rsi, rdi
    mov rdi, rsp
    call ed25519_simd_zip215_candidate
    mov rdi, rsp
    mov rsi, rbx
    call ed25519_simd_check_8_torsion_ifma
    and eax, r12d
    mov rdi, r13
    mov rsi, r14
    mov rdx, r15
    lea rsp, [rbp - 40]
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    pop rbp
    jmp ed25519_simd_zip215_scatter
.size ed25519_simd_zip215_decoded,.-ed25519_simd_zip215_decoded

.popsection
