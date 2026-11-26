"""Integer certificate for the final frame inequality. Python standard library."""
from fractions import Fraction

def pair_value(r, s, overlap):
    # Fifteen times the ordinary centered scalar product.
    return 15*overlap - r*s

def chord(r, s, last):
    values = [pair_value(r, s, e+1)**2 for e in range(last+1)]
    base = values[0]
    slope = max(Fraction(value-base, e) for e, value in enumerate(values) if e)
    assert all(value <= base+slope*e for e, value in enumerate(values))
    return base, slope

def verify():
    row = [pair_value(4, 4, e+1)**2 for e in range(4)]
    slope = row[1] - row[0]
    extra = [v-row[0]-slope*i for i,v in enumerate(row)]
    assert extra == [0,0,450,1350]
    lb, ls = chord(4,5,3)
    hb, hs = chord(5,5,4)
    # Derive the high-row weight by cancelling the free cross-excess coefficient.
    weight = Fraction(slope, 2*ls)
    wl, wh = weight.denominator, weight.numerator
    assert (wl,wh) == (70,13)
    for n in range(20,24):
        t = 60-2*n
        trace = wl*n*pair_value(4,4,4) + wh*t*pair_value(5,5,5)
        margins = []
        for d in range(2):
            for m in range(7):
                for cross in range(5*n+1):
                    low_other = n*(n-1)*row[0] + slope*(5*n-cross) + 2*d*extra[3]+2*m*extra[2]
                    low = n*pair_value(4,4,4)**2 + low_other
                    mixed = n*t*lb + ls*cross
                    high = t*pair_value(5,5,5)**2 + t*(t-1)*hb + hs*16*t
                    potential = wl**2*low + 2*wl*wh*mixed + wh**2*high
                    margins.append(trace**2 - 14*potential)
        worst = min(margins)
        if worst <= 0 or worst.denominator != 1:
            raise AssertionError((n,worst))
        print(f"n={n}, t={t}, minimum integer contradiction margin={worst}")
    # Direct-coordinate positive control for the trace inequality on real masks.
    masks = [set(range(4)), {0,4,5,6}, {1,4,7,8,9}, {2,5,10,11,12}]
    weights = [wl,wl,wh,wh]
    coords = [[15*int(i in mask)-len(mask) for i in range(15)] for mask in masks]
    frame = [[sum(w*u[i]*u[j] for w,u in zip(weights,coords)) for j in range(15)] for i in range(15)]
    tr = sum(frame[i][i] for i in range(15))
    energy = sum(a*a for row_ in frame for a in row_)
    pair_energy = sum(wa*wb*pair_value(len(a),len(b),len(a&b))**2
                      for wa,a in zip(weights,masks) for wb,b in zip(weights,masks))
    assert energy == 225*pair_energy and tr**2 <= 14*energy
    print("Coordinate and pair expansions agree on the positive control.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    verify()
