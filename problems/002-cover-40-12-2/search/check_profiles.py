"""An integer profile relaxation for a block automorphism with three cycles of length five."""
from functools import lru_cache
from itertools import product
import time

def check():
    # A free orbit uses p_i slots in each block of cycle i and accounts for five points.
    free=[(a,b,c,5) for a,b,c in product(range(6),repeat=3)
          if 4<=a+b+c<=8 and 3*a+b>=5
          and (a+b+c!=4 or sorted([a,b,c])==[0,1,3])]
    # An invariant point type consists of entire cycles and has one point per copy.
    fixed=[(a,b,c,1) for a,b,c in product(range(2),repeat=3) if a+b>0]
    @lru_cache(None)
    def feasible(a,b,c,n):
        if n==0:return True
        for x,y,z,k in free+fixed:
            if x<=a and y<=b and z<=c and k<=n and feasible(a-x,b-y,c-z,n-k):return True
        return False
    result=feasible(9,11,12,35)
    print("relaxed profile feasibility:",result,"states:",feasible.cache_info().currsize)
    return result

if __name__=="__main__":
    start=time.process_time()
    result=check()
    print("cpu_seconds:",time.process_time()-start)
