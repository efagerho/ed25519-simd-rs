#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

extern void probe(uint64_t *out, const uint8_t *message, uint64_t count);

void observe(uint64_t seed) {
    long page_size = sysconf(_SC_PAGESIZE);
    if (page_size < 64) abort();
    size_t page = (size_t)page_size;
    uint8_t *mapping = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED || mprotect(mapping + page, page, PROT_NONE))
        abort();

    size_t count = seed % 64;
    uint8_t *input = mapping + page - count;
    for (size_t i = 0; i < count; ++i)
        input[i] = (uint8_t)(13 * i + seed);
    uint64_t out[16];
    probe(out, input, count);
    for (size_t i = 0; i < count; ++i)
        if (input[i] != (uint8_t)(13 * i + seed)) abort();
    printf("%" PRIu64, seed);
    for (size_t i = 0; i < 16; ++i) printf(" %" PRIu64, out[i]);
    putchar('\n');
    if (munmap(mapping, 2 * page)) abort();
}
