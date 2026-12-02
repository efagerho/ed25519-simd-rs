#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

struct output {
    uint64_t words[8];
    uint8_t union_bytes[64];
};

extern uint64_t probe(struct output *result, uint64_t seed);

void observe(uint64_t seed) {
    const uint64_t threshold = UINT64_C(1) << 63;
    struct output result;
    for (unsigned lane = 0; lane < 8; ++lane) {
        if ((seed >> lane) & 1)
            result.words[lane] = threshold;
        else
            result.words[lane] = ((seed >> (8 + lane)) & 1) ? threshold - 1 : UINT64_MAX;
    }
    uint64_t mask = probe(&result, seed);
    uint64_t union_mask = 0;
    for (unsigned bit = 0; bit < 64; ++bit)
        union_mask |= (uint64_t)(result.union_bytes[bit] >> 7) << bit;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64, seed, mask, union_mask);
    for (unsigned lane = 0; lane < 8; ++lane)
        printf(" %" PRIu64, result.words[lane]);
    putchar('\n');
}
