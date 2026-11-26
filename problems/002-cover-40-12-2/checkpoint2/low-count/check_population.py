"""Necessary integer conditions from Gram rank and triple-overlap matching."""
from functools import cache

@cache
def min_square_sum(n, two, four):
    limits = [2]*two + [4]*four + [12]*(15-two-four)
    degrees = [0]*15
    for _ in range(4*n):
        free = [i for i, cap in enumerate(limits) if degrees[i]<cap]
        if not free:
            return None
        i = min(free, key=degrees.__getitem__)
        degrees[i] += 1
    return sum(a*a for a in degrees)

def feasible(n,d):
    singles = n-2*d
    for x in range(min(d,singles)+1):
        for y in range((singles-x)//2+1):
            pairs = 2*x+y
            if 6300*pairs + 18900*d < 961*n*n-20370*n:
                continue
            for two in range(x+(x+1)//2,16):
                for four in range(16-two):
                    if 2*two + 4*four < 3*x+2*y:
                        continue
                    ss = min_square_sum(n,two,four)
                    if ss is not None and ss <= n*n+8*n:
                        return (x,y,two,four)
    return None

def main():
    rows = {n:[d for d in range(7) if feasible(n,d) is not None] for n in range(20,30)}
    for n,ds in rows.items():
        print(n, ds)
    expected = {n:list(range(7)) for n in range(20,25)}
    expected.update({25:list(range(1,7)),26:[4,5,6],27:[5,6],28:[],29:[]})
    assert rows == expected
    # Independent optimum: with mean above four, every light cap is saturated
    # before the others reach their balanced final degrees.
    for n in range(20,30):
        for two in range(16):
            for four in range(16-two):
                other = 15-two-four
                remaining = 4*n-2*two-4*four
                closed_form = None
                if other and remaining <= 12*other:
                    base,extra = divmod(remaining,other)
                    closed_form = 4*two+16*four+(other-extra)*base**2+extra*(base+1)**2
                assert min_square_sum(n,two,four) == closed_form
    return rows

if __name__=="__main__":
    main()
