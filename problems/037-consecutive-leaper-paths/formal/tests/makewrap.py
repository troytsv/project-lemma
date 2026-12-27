"""Transcribe the shortest odd witness and switch only its second orientation."""
from pathlib import Path
import sys,contextlib,io
sys.path.insert(0,str(Path(__file__).resolve().parent))
from visible import initial
from physical import read, reject, maximal, ports

with contextlib.redirect_stdout(io.StringIO()):
    _,good=initial(3,15)
assert len(good)==118 and good[0]==(3,2) and good[58:60]==[(3,10),(6,14)]
other=good[:59]+good[:58:-1]
assert other[59]==(6,6) and other[-1]==(6,14)
for P in [good,other]:
    read(3,15,P)
    assert [ports(3,P,False,a)[1] for a in (0,1)]==[((5,0),(1,3)),((4,0),(8,3))]
maximal(3,15,good,True)
assert reject('move',lambda:read(3,15,other,True))==('move',(6,14),(3,2))
def table(L,k):
    return ',\n     '.join(','.join(str(v).replace(' ','') for v in L[j:j+k]) for j in range(0,len(L),k))

print("""module

public import Witness

@[expose] public section

namespace Wrap
open Thin Zebra
set_option maxRecDepth 4096

/-- The two peeled chains on the 10 by 15 board, in closing order. -/
def good (i : Fin 118) : Cell 10 15 :=
  let v : Array (Cell 10 15) :=
    #["""+table(good,10)+"""]
  v[i.val]'i.isLt

/-- Reverse the second chain alone. -/
def other (i : Fin 118) := good (if _h : i.val<59 then i else ⟨176-i.val,by omega⟩)

def idx (z : Cell 10 15) : Fin 118 :=
  let v : Array (Fin 118) :=
    #["""+table([{z:i for i,z in enumerate(good)}.get((j,k),0) for j in range(10) for k in range(15)],15)+"""]
  v[15*z.1.val+z.2.val]'(show 15*z.1.val+z.2.val<150 by omega)

theorem close_test :
    (IsPath (Leap 3) good ∧ Closes (Leap 3) good) ∧
    (IsPath (Leap 3) other ∧ ¬ Closes (Leap 3) other) ∧
    other 0=(3,2) ∧ other 117=(6,14) ∧
    Link false other (5,0) (1,3) ∧ Link false other (4,0) (8,3) := by
  have right := read_cycle (r:=3) good idx (by decide)
    (by decide +kernel) (by unfold Leap Gap; decide +kernel)
  have orig : Function.Injective good := right.1.1
  have inj : Function.Injective other := by
    intro i j e
    unfold other at e
    have u := congrArg Fin.val (orig e)
    apply Fin.ext
    split at u <;> split at u
    · exact u
    · change i.val=176-j.val at u; omega
    · change 176-i.val=j.val at u; omega
    change 176-i.val=176-j.val at u; omega
  have h : ∀ i : Fin 118, i.val+1 < 118 → Leap 3 (other i) (other (turn i)) := by
    unfold Leap Gap
    decide +kernel
  refine ⟨right,⟨⟨inj,?_⟩,?_⟩,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j p
    have z : turn i=j := Fin.ext ((turn_val i (by omega)).trans p.symm)
    exact z ▸ h i (by omega)
  · intro bad
    have q := bad.2 (117:Fin 118) 0 rfl rfl
    exact (by unfold Leap Gap; decide +kernel : ¬ Leap 3 (other 117) (other 0)) q""")
for u,v in (((5,0),(1,3)),((4,0),(8,3))):
    print(f'  · exact ⟨{other.index(u)},{other.index(v)},by decide +kernel⟩')
print("\nend Wrap")
