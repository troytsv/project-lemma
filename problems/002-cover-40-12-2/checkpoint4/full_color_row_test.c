/* Numeric row test on expanded multiplicities for the color-tree planner. */

#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

EXPORT int sample_row_test(const unsigned short *rows, int count) {
    int loads[15] = {0};
    int charges[24] = {0};
    unsigned short types[24];
    int partners[24] = {0};
    int distinct = 0;
    if (count < 1 || count > 24) return 0;
    for (int j = 0; j < count; ++j) {
        unsigned row = rows[j];
        if (row >= (1u << 15) || __builtin_popcount(row) != 4) return 0;
        for (unsigned bits = row; bits; bits &= bits - 1) {
            if (++loads[__builtin_ctz(bits)] > 12) return 0;
        }
        charges[j] += 3;
        for (int i = 0; i < j; ++i) {
            int overlap = __builtin_popcount(rows[i] & row);
            if (!overlap) return 0;
            charges[i] += overlap - 1;
            charges[j] += overlap - 1;
            if (charges[i] > 8 || charges[j] > 8) return 0;
        }
        int i = 0;
        while (i < distinct && types[i] != row) ++i;
        if (i == distinct) types[distinct++] = (unsigned short)row;
    }
    for (int i = 0; i < distinct; ++i) {
        for (int j = i + 1; j < distinct; ++j) {
            unsigned common = types[i] & types[j];
            if (__builtin_popcount(common) != 3) continue;
            if (++partners[i] > 1 || ++partners[j] > 1) return 0;
            unsigned left = types[i] ^ common;
            unsigned right = types[j] ^ common;
            int pivots = 0;
            for (int k = 0; k < count; ++k) {
                if ((rows[k] & (left | right)) == (left | right)) return 0;
                pivots += (rows[k] & common) == common;
            }
            if (loads[__builtin_ctz(left)] + 2 * pivots > 8 ||
                loads[__builtin_ctz(right)] + 2 * pivots > 8) return 0;
        }
    }
    return 1;
}
