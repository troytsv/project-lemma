import TinyEightRead
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

structure Data where
  gate : Nat
  even : Nat
  odd : Nat
  few : Bool

def won (s : Data) (d m : Nat) := (if d=0 then s.even else s.odd).testBit m

structure Law (a : Nat) (J : Mark) (s : Data) : Prop where
  mark : ∀ {Q m},View a Q m → 3≤pop Q 6 (a-16) → (J Q ↔ s.gate.testBit m)
  floor : ∀ {Q m d},View a Q m → 3≤pop Q 6 (a-16) → Roof a Q →
    pop Q 6 (a-7)%2=d → won s d m → Loss a 8 J Q

def head : Data := ⟨Cube.Head.low,Cube.Head.p2,Cube.Head.p3,false⟩
theorem headLaw (ha : 31≤a) : Law a (Head.trigger a) head := by
  constructor
  · intro Q m v p
    have g : 3≤west a Q := Nat.le_trans p (monoPop Q (by omega))
    rw [←Cube.Head.mark_ok (by omega) v,or_iff_right (by intro h;have :=h.1;omega)];rfl
  intro Q m d v g h e z
  exact Cube.Head.read (by omega) h (Nat.le_trans (Nat.le_trans (by decide:2≤3) g) (monoPop Q (by omega))) e v.small v.read z

structure State where
  m : Nat
  u : Bool
  v : Bool
  deriving DecidableEq

def spot (a i : Nat) := if i<19 then cell a i else 2*a-5+(i-19)

def State.seen (s : State) (i : Nat) := if i<19 then s.m.testBit i else if i=19 then s.u else s.v
def State.del (s : State) (i : Nat) : State :=
  ⟨if i<19 then child s.m i else s.m,
   s.u && decide ((i<3 ∨ 9≤i) ∧ i≠19),s.v && decide ((i<4 ∨ 10≤i) ∧ i≠20)⟩

structure Decode (a : Nat) (P : Board) (s : State) : Prop where
  low : View a P s.m
  roof : ∀ z,P z → z<a+6 ∨ z=2*a-5 ∨ z=2*a-4
  left : s.u ↔ P (2*a-5)
  right : s.v ↔ P (2*a-4)

variable {s : State}
theorem Decode.pos (v : Decode a P s) (ha : 31≤a) (l : i<21) :
    s.seen i ↔ P (spot a i) := by
  unfold State.seen spot
  split
  · exact v.low.read _ (by omega)
  split
  · rw [show 2*a-5+(i-19)=2*a-5 by omega];exact v.left
  rw [show 2*a-5+(i-19)=2*a-4 by omega];exact v.right

theorem Decode.step (v : Decode a P s) (ha : 31≤a) (l : i<21) (live : s.seen i) :
    Decode a (cut a 8 P (spot a i)) (s.del i) := by
  refine ⟨?_,fun _ q=>v.roof _ q.1,?_,?_⟩
  · simp only [State.del,spot]
    split
    · next z=>exact v.low.hit (by omega) z (by rwa [State.seen,ite_eq_left z] at live)
    refine ⟨v.low.small,?_⟩
    intro j r;rw [v.low.read _ r,cut,and_iff_left (by unfold D cell;split <;>omega)]
  · simp only [State.del,Bool.and_eq_true,decide_eq_true_eq,v.left,cut]
    apply and_congr_right;intro;unfold spot cell D;split <;>first | omega | split <;>omega
  simp only [State.del,Bool.and_eq_true,decide_eq_true_eq,v.right,cut]
  apply and_congr_right;intro;unfold spot cell D;split <;>first | omega | split <;>omega

theorem timeEq (ha : 31≤a) (l : i<21) (r : x≤a-7) :
    pop (cut a 8 P (spot a i)) 6 x=pop P 6 x := by
  apply popEq;intro z b c;unfold cut;apply and_iff_left
  unfold spot cell D;split <;>first | omega | split <;>omega

theorem terminal (v : Decode a P s) (e : s.u=false) (f : s.v=false) :
    Roof a P := by
  intro z p
  rcases v.roof z p with l|rfl|rfl
  · exact l
  · have :=v.left.mpr p;rw [e] at this;contradiction
  have :=v.right.mpr p;rw [f] at this;contradiction

def set0 (r : Data) : List State :=
  if r.few then [⟨19963,true,false⟩,⟨16891,true,false⟩] else [
  ⟨19451,true,false⟩,⟨19451,false,true⟩,⟨19447,false,true⟩,⟨19963,true,false⟩,
  ⟨7161,true,true⟩,⟨16891,true,false⟩,⟨17395,false,true⟩]

def goal (r : Data) (s : State) :=
  if s.u || s.v then decide (s∈set0 r) else won r 0 s.m

def checkStep (r : Data) (s : State) :=
  !r.gate.testBit s.m &&
  (List.range 19).any (fun i=>s.m.testBit i && won r 1 (child s.m i)) &&
  (List.range 21).all fun i=>
    let t:=s.del i
    !s.seen i || r.gate.testBit t.m ||
      (List.range 21).any fun j=>t.seen j && goal r (t.del j)

theorem checkHead : (set0 head).all (checkStep head) = true := by decide +kernel
#print axioms checkHead
#print axioms headLaw

end
end Interval.Eight.Quiet

