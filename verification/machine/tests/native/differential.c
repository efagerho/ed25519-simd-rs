/* Execute single instructions from a seeded architectural state.

   Each input line is: id seed replaced lanes[8] gpr[16] k[8] zf cf length
   bytes[length]. The bytes are the Coq encoder's output for one valid
   instruction of the modeled subset, never a control transfer. Memory
   operands address the private data page; RSP points into it. The output
   line is the id followed by the observation in the order of
   Machine.tests.Differential.observe. A faulting instruction reports FAULT
   with its signal and the run continues. */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct state { uint64_t gpr[16]; uint64_t flags; uint64_t k[8]; uint64_t zmm[32][8]; };
struct state state_in, state_out;
uint64_t host_rsp, code_entry;
void differential_enter(void);
extern char differential_after[];

#define CODE_AT 0x10000000UL
#define DATA_AT 0x20000000UL
#define DATA_SIZE 512

static sigjmp_buf resume;
static void on_fault(int sig) { siglongjmp(resume, sig); }

static uint64_t lane_seed(uint64_t seed, uint64_t idx) {
    uint64_t v = (seed + 1) * 0x9E3779B97F4A7C15ULL + idx * 0xC2B2AE3D27D4EB4FULL;
    switch (seed % 3) { case 0: return v; case 1: return v % 4; default: return v & ((1ULL << 53) - 1); }
}
static uint8_t byte_seed(uint64_t seed, uint64_t i) {
    return (uint8_t)(((seed + 7) * 131 + i * 197 + (i * i) % 251) % 256);
}

int main(void) {
    int flags = MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE;
    uint8_t *code = mmap((void *)CODE_AT, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, flags, -1, 0);
    uint8_t *data = mmap((void *)DATA_AT, 4096, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (code != (void *)CODE_AT || data != (void *)DATA_AT) { perror("mmap"); return 2; }
    /* A fault arrives with RSP inside the data page; handle it elsewhere. */
    stack_t alternate = { .ss_sp = malloc(1 << 18), .ss_size = 1 << 18 };
    struct sigaction action;
    memset(&action, 0, sizeof action);
    action.sa_handler = on_fault;
    action.sa_flags = SA_ONSTACK | SA_NODEFER;
    if (!alternate.ss_sp || sigaltstack(&alternate, 0)) return 2;
    sigaction(SIGSEGV, &action, 0); sigaction(SIGILL, &action, 0);
    sigaction(SIGBUS, &action, 0); sigaction(SIGFPE, &action, 0);
    code_entry = CODE_AT;
    char *line = 0; size_t capacity = 0;
    while (getline(&line, &capacity, stdin) > 0) {
        char *p = line;
        unsigned long long id = strtoull(p, &p, 10);
        uint64_t seed = strtoull(p, &p, 10), replaced = strtoull(p, &p, 10), lanes[8];
        for (int j = 0; j < 8; j++) lanes[j] = strtoull(p, &p, 10);
        for (int j = 0; j < 16; j++) state_in.gpr[j] = strtoull(p, &p, 10);
        for (int j = 0; j < 8; j++) state_in.k[j] = strtoull(p, &p, 10);
        uint64_t zf = strtoull(p, &p, 10), cf = strtoull(p, &p, 10), length = strtoull(p, &p, 10);
        if (length == 0 || length > 15) return 2;
        for (uint64_t j = 0; j < length; j++) code[j] = (uint8_t)strtoull(p, &p, 10);
        static const uint8_t back[6] = {0xFF, 0x25, 0, 0, 0, 0}; /* jmp [rip+0] */
        uint64_t target = (uint64_t)differential_after;
        memcpy(code + length, back, sizeof back);
        memcpy(code + length + sizeof back, &target, sizeof target);
        state_in.flags = 0x202 | cf | (zf << 6);
        for (int r = 0; r < 32; r++)
            for (int j = 0; j < 8; j++)
                state_in.zmm[r][j] = (uint64_t)r == replaced ? lanes[j] : lane_seed(seed, 8 * r + j);
        memset(data, 0, 4096);
        for (int j = 0; j < DATA_SIZE; j++) data[j] = byte_seed(seed, j);
        int sig = sigsetjmp(resume, 1);
        if (sig) { printf("FAULT %llu %d\n", id, sig); fflush(stdout); continue; }
        differential_enter();
        printf("%llu", id);
        for (int j = 0; j < 16; j++) printf(" %llu", (unsigned long long)state_out.gpr[j]);
        for (int r = 0; r < 32; r++)
            for (int j = 0; j < 8; j++) printf(" %llu", (unsigned long long)state_out.zmm[r][j]);
        for (int j = 0; j < 8; j++) printf(" %llu", (unsigned long long)state_out.k[j]);
        printf(" %llu %llu", (unsigned long long)((state_out.flags >> 6) & 1), (unsigned long long)(state_out.flags & 1));
        for (int j = 0; j < DATA_SIZE; j++) printf(" %u", data[j]);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
