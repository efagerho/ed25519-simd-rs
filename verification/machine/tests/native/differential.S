/* Enter one instruction with a complete register state and capture the
   state it leaves. state_in and state_out hold sixteen general registers,
   RFLAGS, eight opmasks and thirty-two ZMM registers at offsets 0, 128, 136
   and 200. The instruction's bytes are followed by an indirect jump back to
   differential_after, so no register or flag changes between the
   instruction and the capture: MOV, VMOVDQU64 and KMOVQ leave RFLAGS alone. */
.intel_syntax noprefix
.text
.globl differential_enter
.globl differential_after
differential_enter:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    mov [rip+host_rsp], rsp
.irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    vmovdqu64 zmm\i, [rip+state_in+200+64*\i]
.endr
.irp i,0,1,2,3,4,5,6,7
    kmovq k\i, [rip+state_in+136+8*\i]
.endr
    push qword ptr [rip+state_in+128]
    popfq
    mov rax, [rip+state_in+0]
    mov rcx, [rip+state_in+8]
    mov rdx, [rip+state_in+16]
    mov rbx, [rip+state_in+24]
    mov rbp, [rip+state_in+40]
    mov rsi, [rip+state_in+48]
    mov rdi, [rip+state_in+56]
    mov r8, [rip+state_in+64]
    mov r9, [rip+state_in+72]
    mov r10, [rip+state_in+80]
    mov r11, [rip+state_in+88]
    mov r12, [rip+state_in+96]
    mov r13, [rip+state_in+104]
    mov r14, [rip+state_in+112]
    mov r15, [rip+state_in+120]
    mov rsp, [rip+state_in+32]
    jmp qword ptr [rip+code_entry]
differential_after:
    mov [rip+state_out+0], rax
    mov [rip+state_out+8], rcx
    mov [rip+state_out+16], rdx
    mov [rip+state_out+24], rbx
    mov [rip+state_out+32], rsp
    mov [rip+state_out+40], rbp
    mov [rip+state_out+48], rsi
    mov [rip+state_out+56], rdi
    mov [rip+state_out+64], r8
    mov [rip+state_out+72], r9
    mov [rip+state_out+80], r10
    mov [rip+state_out+88], r11
    mov [rip+state_out+96], r12
    mov [rip+state_out+104], r13
    mov [rip+state_out+112], r14
    mov [rip+state_out+120], r15
    mov rsp, [rip+host_rsp]
    pushfq
    pop rax
    mov [rip+state_out+128], rax
.irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    vmovdqu64 [rip+state_out+200+64*\i], zmm\i
.endr
.irp i,0,1,2,3,4,5,6,7
    kmovq [rip+state_out+136+8*\i], k\i
.endr
    vzeroupper
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
.section .note.GNU-stack,"",@progbits
