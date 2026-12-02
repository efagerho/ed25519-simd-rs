.intel_syntax noprefix
.text
.global probe, probe_end
.hidden probe, probe_end
probe:
    mov rcx, rdx
    mov eax, 128
    vpbroadcastb zmm24, eax
    mov eax, 1
    shl rax, cl
    kmovq k1, rax
    dec rax
    kmovq k2, rax
    vmovdqu8 zmm8{k2}{z}, [rsi]
    vmovdqu8 zmm8{k1}, zmm24
    vmovdqu64 [rdi], zmm8
    mov rcx, rdx
    shr rcx, 3
    mov eax, 1
    shl rax, cl
    dec rax
    kmovw k2, eax
    vmovdqu64 zmm9{k2}{z}, [rsi]
    vmovdqu64 [rdi+64], zmm9

    mov eax, 256
    kmovw k3, eax
    vmovdqa64 zmm10{k3}{z}, [rsi+1]
    vmovdqa64 [rsi+1]{k3}, zmm10
    vzeroupper
    ret
probe_end:
.section .note.GNU-stack,"",@progbits
