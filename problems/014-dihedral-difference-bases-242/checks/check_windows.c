/* Independent search in the cyclic sequence of successive high-digit differences.
   The first fibre consists of p+2 entries. Coverage forces one copy of every
   digit and exactly two surplus copies, enumerated as an unordered pair. */
extern int printf(const char *, ...);
enum { LIMIT = 11 };
static int p, available[LIMIT], digits[2*LIMIT];
static unsigned histograms, sequences, solutions;

static void check_sequence(void) {
    ++sequences;
    for (int s = 2; s <= p/2; ++s) {
        int sum = 0;
        for (int i = 0; i < s; ++i)
            sum += digits[i];
        unsigned cover = 1u << ((sum+p-1) % p);
        for (int i = 0; i < p; ++i) {
            cover |= 1u << (sum % p);
            if (i == p-s)
                cover |= 1u << ((sum+1) % p);
            sum += digits[i+s] - digits[i];
        }
        if (cover != (1u << p)-1)
            return;
    }
    ++solutions;
}

static void permute(int i) {
    if (i == p-1) {
        check_sequence();
        return;
    }
    for (int z = 0; z < p; ++z) {
        if (available[z] == 0) continue;
        --available[z];
        digits[i] = digits[p+i] = z;
        permute(i+1);
        ++available[z];
    }
}

static int check(int prime, unsigned expected_histograms, unsigned expected_sequences,
                 unsigned expected_solutions) {
    p = prime;
    histograms = sequences = solutions = 0;
    for (int a = 0; a < p; ++a) {
        for (int b = a; b < p; ++b) {
            int sum = p*(p-1)/2 + a + b;
            int v = (sum+1) % p;
            for (int z = 0; z < p; ++z)
                available[z] = 1 + (z == a) + (z == b);
            int fixed[] = {0, p-1, v, (v+1) % p};
            int fits = 1;
            for (int j = 0; j < 4; ++j)
                if (--available[fixed[j]] < 0) fits = 0;
            if (!fits) continue;
            ++histograms;
            digits[0] = digits[p] = 0;
            digits[p-1] = digits[2*p-1] = v;
            permute(1);
        }
    }
    printf("p=%d: %u histograms, %u sequences, %u complete families\n",
           p, histograms, sequences, solutions);
    return histograms != expected_histograms || sequences != expected_sequences
           || solutions != expected_solutions;
}

int main(void) {
    if (check(7, 18, 1300, 10)) return 1;
    return check(11, 50, 8527680, 0);
}
