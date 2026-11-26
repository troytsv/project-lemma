"""Compare every marked ten-core's code with the known optimal nine-word codes."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"checkpoint2"/"enumeration"))
from enumerate_lines import WORDS,cliques,indices

def check():
    universe=(1<<len(WORDS))-1
    six=set(cliques(6,universe))
    extend=Counter()
    nine=list(cliques(9,universe))
    for full in nine:
        for subset in combinations(indices(full),6):
            extend[sum(1<<i for i in subset)]+=1
    print("six-word sets:",len(six),"nine-word sets:",len(nine),
          "completion multiplicities:",Counter(extend[c] for c in six))
    assert len(six)==6048 and set(extend)<=six
    assert len(nine)==72 and all(extend[c]==1 for c in six)
    return len(nine),Counter(extend[c] for c in six)

if __name__=="__main__":
    check()
