/* Deterministic hint choice. Every returned byte is independently replayed. */

#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

EXPORT int sample_reject_hint(const unsigned short *rows, int count) {
    if (count < 1 || count > 24) return -1;
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < count; ++j) {
            if (!(rows[i] & rows[j])) return 4 * i;
        }
    }
    for (int i = 0; i < count; ++i) {
        int charge = 0;
        for (int j = 0; j < count; ++j)
            charge += __builtin_popcount(rows[i] & rows[j]) - 1;
        if (charge > 8) return 4 * i + 1;
    }
    int loads[15] = {0};
    for (int i = 0; i < count; ++i) {
        if (rows[i] >= (1u << 15)) return -1;
        for (unsigned bits = rows[i]; bits; bits &= bits - 1)
            ++loads[__builtin_ctz(bits)];
    }
    for (int column = 0; column < 15; ++column) {
        if (loads[column] > 12) return 4 * column + 2;
    }
    for (int i = 0; i < count; ++i) {
        unsigned row = rows[i];
        unsigned partner = 0;
        for (int j = 0; j < count; ++j) {
            unsigned other = rows[j];
            if (__builtin_popcount(row & other) != 3) continue;
            if (partner && partner != other) return 4 * i + 3;
            partner = other;
        }
        if (!partner || __builtin_popcount(row) != 4 || __builtin_popcount(partner) != 4)
            continue;
        unsigned common = row & partner;
        unsigned left = row ^ common;
        unsigned right = partner ^ common;
        int pivots = 0;
        for (int j = 0; j < count; ++j) {
            unsigned other = rows[j];
            if ((other & (left | right)) == (left | right)) return 4 * i + 3;
            pivots += (other & common) == common;
        }
        if (loads[__builtin_ctz(left)] + 2 * pivots > 8 ||
            loads[__builtin_ctz(right)] + 2 * pivots > 8)
            return 4 * i + 3;
    }
    return -1;
}
