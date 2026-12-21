import CapNodes
import SevenAtlas
import SevenTouch

namespace Route38
open Route7 Route7.Book

def clean (T : Chart) : Bool :=
  T.Nodup && !(T.any fun x => T.any fun y => x != y && T.contains (refl x y))

/- Six labels are present, including the distinguished u and v, which may
coincide. If 2u-x=2a-b survives deletion of u and x is the extra label,
then b≠x. For a=x use 3x=2u+b, otherwise x=2u-2a+b. -/
def extend (T : Chart) (u v : V) (m : Nat) : List Region :=
  let B := T.filter fun y => y != u && y != v
  let L := (T.filter (· != u)).flatMap fun a =>
    B.map fun b => T ++ [plus (times 2 (minus u a)) b]
  let R := B.map fun b => T.map (times 3) ++ [plus (times 2 u) b]
  ((L ++ R).filter clean).map (·,m)

def a : V := (1,0,0,0)
def b : V := (0,1,0,0)
def c : V := (0,0,1,0)
def d : V := (0,0,0,1)

def single0 : Chart := [O,a,times 3 a,b,c,d]
def single1 : Chart := [O,a,b,plus b (times 2 a),c,d]
def double0 : Chart := [a,times 3 a,O,b,c,d]
def double1 : Chart := [b,plus b (times 2 a),O,a,c,d]

def baseCases : List Region :=
  [R00,R01,R02,(R03.1,4),(R04.1,4)] ++
    extend single0 O O 2 ++ extend single1 O O 2 ++
    extend double0 a (times 3 a) 3 ++ extend double1 b (plus b (times 2 a)) 3

end Route38
