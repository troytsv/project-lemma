/* Exact prefix-pruning replay of the normalized, zero-deficit search.
   Compile with cc -O2 -std=c11 -Wall -Wextra -Werror checks/check_normalized.c.
   The separate Lean proof uses a grid of bit masks for the missing targets. */
extern int printf(const char *, ...);

enum { LIMIT = 11, SQUARE = LIMIT * LIMIT, FIBRES = LIMIT / 2 };
typedef struct { unsigned seen[FIBRES]; unsigned repeats[FIBRES]; } Prefix;
typedef struct { unsigned fibre; unsigned bit; } Difference;
static Difference oriented[SQUARE][SQUARE];
static int points[LIMIT + 1];
static int p;
static unsigned solutions;

static void extend(int size, const Prefix *parent) {
    if (size == p + 1) {
        ++solutions;
        return;
    }
    for (int high = 0; high < p; ++high) {
        int point = size - 1 + p * high;
        Prefix next = *parent;
        int j;
        for (j = 0; j < size; ++j) {
            Difference delta = oriented[point][points[j]];
            unsigned f = delta.fibre;
            /* At completion each fibre has p+2 pairs for p required digits.
               Its third repeat prevents success regardless of later choices. */
            if ((next.seen[f] & delta.bit) && ++next.repeats[f] > 2)
                break;
            next.seen[f] |= delta.bit;
        }
        if (j == size) {
            points[size] = point;
            extend(size + 1, &next);
        }
    }
}

static int check(int prime, unsigned expected) {
    p = prime;
    int n = p*p;
    int pair_counts[FIBRES] = {0};
    int residues[LIMIT + 1] = {0};
    for (int i = 2; i <= p; ++i)
        residues[i] = i - 1;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int d = (i + n - j) % n;
            if (d % p == 0) continue;
            if (d % p > p/2) d = n-d;
            oriented[i][j] = (Difference){(unsigned)(d % p - 1), 1u << (d/p)};
        }
    }
    for (int i = 2; i <= p; ++i)
        for (int j = 0; j < i; ++j)
            ++pair_counts[oriented[residues[i]][residues[j]].fibre];
    for (int f = 0; f < p/2; ++f)
        if (pair_counts[f] != p+2) return 1;
    points[0] = 0;
    points[1] = p;
    points[2] = 1;
    Prefix prefix = {{0}, {0}};
    prefix.seen[0] = oriented[1][0].bit | oriented[1][p].bit;
    solutions = 0;
    extend(3, &prefix);
    printf("p=%d: %u normalized complete families (expected %u)\n", p, solutions, expected);
    return solutions != expected;
}

int main(void) {
    if (check(7, 10)) return 1;
    return check(11, 0);
}
