"""Cross-check the history figure with whole boards, the physical rule."""
import sys
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import replay
if not __debug__:raise RuntimeError("assertions required")
def word(board):
    return ''.join(str(next(j for j,peg in enumerate(board,1) if d in peg)) for d in range(1,6))
def trace(omit,moves):
    s=replay.opening(5)
    for edge in moves.split():
        b,d,h=replay.moves(s)[edge]
        if omit and s[1] and s[1]!=d:h=()
        s=b,d,h
    board,d,h=s
    return [word(t) for t in h+(board,)],sorted(replay.moves(s))
assert trace(False,"12")==trace(True,"12")==(['11111','21111'],['13','23'])
assert trace(False,"12 13")==(['21111','23111'],['23'])
assert trace(True,"12 13")==(['23111'],['13','23'])
assert trace(True,"12 13 23")==(['33111'],['12','13','23'])
assert trace(True,"12 13 23 23")==(['33111','23111'],['13'])
assert trace(True,"12 13 23 23 13")==(['21111'],['12'])
assert trace(True,"12 13 23 23 13 12")==(['11111'],[])
assert trace(True,"12 13 13 12")==(['11111'],[])
print('Both histories after the opening, all retained boards and legal edge sets passed')
