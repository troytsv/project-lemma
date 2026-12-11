/* Full p=31 quotient replay by inversion in the symmetric group algebra. */
#include <stdio.h>

typedef unsigned long long packed_weights;

enum { P = 31, H = 15, A = 26, B = 37, A_INV = 6 };
static int t[H + 1][H + 1];
static int alpha[P];
static int weights[H];
static int generators[H];
static unsigned long long visits, orbits, covered, mixed, raw, parity;

static void initialize(void) {
    /* T_i(2 + z) = x^i + x^(-i), where z = x + x^(-1) - 2. */
    t[0][0] = 2;
    t[1][0] = 2;
    t[1][1] = 1;
    for (int i = 2; i <= H; i++) {
        for (int j = 0; j <= i; j++) {
            int shifted = j == 0 ? 0 : t[i - 1][j - 1];
            t[i][j] = (P + 2 * t[i - 1][j] + shifted - t[i - 2][j]) % P;
        }
    }
    for (int i = 0, next = 1; i < H; i++, next = (3 * next) % P) {
        generators[i] = next;
    }
}

static int possible_rotation(const int *beta, int require_parity) {
    for (int shift = 0; shift <= H; shift++) {
        int count = 0;
        for (int i = 0; i < P; i++) {
            int j = (i + shift) % P;
            count += alpha[i] * alpha[j] + beta[i] * beta[j];
        }
        if (shift == 0) count -= A + B;
        int needed = P - (shift == 0);
        if (require_parity) {
            int half = shift * 16 % P;
            needed = 2 * needed - (alpha[half] + beta[half] - (shift == 0));
        }
        if (count < needed) return 0;
    }
    return 1;
}

static void verify_mate(const int *beta, int orbit_size) {
    for (int shift = 0; shift <= H; shift++) {
        int count = 0;
        for (int i = 0; i < P; i++) count += alpha[i] * beta[(P + shift - i) % P];
        if (count != P + (shift == 0)) return;
    }
    mixed += orbit_size;
    if (possible_rotation(beta, 0)) raw += orbit_size;
    if (possible_rotation(beta, 1)) parity += orbit_size;
}

static void invert(int orbit_size) {
    int a[H + 1], inv[H + 1], beta[P];
    a[0] = A;
    inv[0] = A_INV;
    for (int j = 1; j <= H; j++) {
        int coefficient = 0;
        for (int i = j; i <= H; i++) coefficient += alpha[i] * t[i][j];
        a[j] = coefficient % P;
        int positive = 0;
        for (int i = 1; i <= j; i++) positive += a[i] * inv[j - i];
        inv[j] = (P - A_INV * positive % P) % P;
    }
    /* The polynomials T_1 through T_15 are monic, so peel off top degrees. */
    int mass = 0;
    for (int i = H; i >= 1; i--) {
        int digit = inv[i];
        beta[i] = beta[P - i] = digit;
        mass += 2 * digit;
        if (mass > B) return;
        for (int j = 0; j < i; j++) {
            inv[j] = (P * P + inv[j] - digit * t[i][j]) % P;
        }
    }
    beta[0] = inv[0];
    mass += beta[0];
    if (mass == B) verify_mate(beta, orbit_size);
    if (mass == B - P && beta[0] == 0) {
        /* A noncentral promotion would need a pair of p's and exceed B. */
        beta[0] = P;
        verify_mate(beta, orbit_size);
    }
}

static void test(packed_weights code) {
    visits++;
    /* Multiplication by 3 rotates the 15 packed noncentral antipodal weights. */
    const packed_weights mask = (1ULL << (4 * H)) - 1;
    packed_weights rotated = code;
    int period = 0;
    do {
        rotated = ((rotated & 15) << (4 * (H - 1))) | ((rotated >> 4) & mask);
        period++;
        if (rotated < code) return;
    } while (rotated != code);
    orbits++;
    covered += period;
    for (int i = 0; i < H; i++) {
        alpha[generators[i]] = alpha[P - generators[i]] = weights[i];
    }
    invert(period);
}

static void enumerate(int position, int remaining, packed_weights code) {
    if (position == H - 1) {
        weights[position] = remaining;
        test((code << 4) | (packed_weights)remaining);
        return;
    }
    for (int next = 0; next <= remaining; next++) {
        weights[position] = next;
        enumerate(position + 1, remaining - next, (code << 4) | (packed_weights)next);
    }
}

int main(void) {
    initialize();
    for (int center = 0; center <= A; center += 2) {
        alpha[0] = center;
        enumerate(0, (A - center) / 2, 0);
    }
    printf("p=31 visits=%llu orbits=%llu covered=%llu mixed=%llu raw=%llu parity=%llu\n",
           visits, orbits, covered, mixed, raw, parity);
    return !(visits == 37442160 && orbits == 2496164 && covered == visits
             && mixed == 1305 && raw == 1050 && parity == 0);
}
