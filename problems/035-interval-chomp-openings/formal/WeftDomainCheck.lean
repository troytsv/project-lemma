import WeftSpec
import TinyFiveDomainCheck

namespace Interval.Rotor.Weft.Witness
open Domain
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
variable {B : Matrix} {W : Nat → Nat → Nat} {a k d i u z p : Nat} {H : Nat → Nat}

def row (w u : Nat) := w >>> (192*u)

def present (w u age d : Nat) (f : Nat → Nat) : Bool :=
  decide (0<u ∧ u≤digit w 0) && agrees (model 22) (row w u) age d f

def valid (k r h z : Nat) : Bool :=
  decide (h ≤ digit z (6-r)+1 ∧ (h=0 → digit z 6≠6 ∧ (k=1 → 6≤r)))

def link (k r j z w table h : Nat) : Bool :=
  if valid k r h z then
    let v := digit table (4*digit z 7+h)
    if r=1 then (if min (digit z 0) h=0 then v==1 else true)
    else present w (digit z (8+h)) (tick (model 22) (digit z 6) h) v (nextMin z j h)
  else true

def boardCheck (k r j w w' table : Nat) : Bool :=
  allBelow (fun u=>allBelow (link k r j (row w (u+1)) w' table) 4) (digit w 0)

def check (B : Matrix) (k d : Nat) (W : Nat → Nat → Nat) : Bool :=
  allBelow (fun t=>
    let a := 22+2*t
    decide ((model a).last < k) || present (W a 0) 1 0 (seed d a) (fun _=>3)) 16 &&
  allBelow (fun r=>allBelow (fun j=>
    boardCheck k r j (W r j) (W (r-1) (min 5 (j+1))) (B r)) 6) 53

def witness (W : Nat → Nat → Nat) (a k i u p : Nat) (H : Nat → Nat) : Prop :=
  let w := W (a-i) (min 5 i)
  (0<u ∧ u≤digit w 0) ∧
    matchRow (model a) (row w u) (age (model a) H k i) p (fun l=>low H k l i)

theorem valid_good (ha : Size a) (ok : Good (model a) a k H) (hi : i<a)
    (seen : matchRow (model a) z (age (model a) H k i) p (fun l=>low H k l i)) :
    valid k (a-i) (H i-k) z = true := by
  have h := allowed_good (fits ha) ok hi seen
  simp only [allowed,decide_eq_true_eq] at h
  unfold valid
  apply decide_eq_true
  have eq : stage (model a) a i+6-span (model a)=6-(a-i) := by
    change (if i<6 then i else if i+6<a then 6+(i-6)%2 else i+14-a)+6-14=6-(a-i)
    unfold Size at ha
    split
    · omega
    split <;> omega
  refine ⟨?_,fun y=>⟨(h.2.1 y).1,fun b=>?_⟩⟩
  · rw [←eq]
    exact h.1
  have f := (h.2.1 y).2 b
  have g := stage_right (fits ha) hi (w:=5) (show 5≤6 by decide)
  change stage (model a) a i+6≤span (model a) at f
  omega

theorem reach (ha : Range k a) (ok : Good (model a) a k H)
    (c : check B k d W = true) (hi : i<a)
    (s : witness W a k i u (eval (tape B a) k H i (seed d a)) H) :
    let z := row (W (a-i) (min 5 i)) u
    let h := H i-k
    let v := eval (tape B a) k H (i+1) (seed d a)
    if a-i=1 then (if min (digit z 0) h=0 then v==1 else true)=true
    else present (W (a-(i+1)) (min 5 (i+1))) (digit z (8+h))
      (tick (model 22) (digit z 6) h) v (nextMin z (min 5 i) h)=true := by
  have := ha.1.2.1
  have b := ok.2.2.1 i hi
  have v := valid_good ha.1 ok hi s.2
  have c1 := atIndex ((Bool.and_eq_true _ _).mp c).2 (show a-i<53 by omega)
  have c2 := atIndex c1 (show min 5 i<6 by omega)
  have c3 := atIndex c2 (show u-1<digit (W (a-i) (min 5 i)) 0 by have := s.1; omega)
  have c4 := atIndex c3 (show H i-k<4 by omega)
  have d7 : digit (row (W (a-i) (min 5 i)) u) 7 =
      eval (tape B a) k H i (seed d a) := s.2.2.1
  rw [show u-1+1=u by have := s.1;omega] at c4
  simp only [link,v,d7,show min 5 (min 5 i+1)=min 5 (i+1) by omega,
    show a-i-1=a-(i+1) by omega] at c4
  dsimp only
  rw [eval]
  unfold tape step
  split
  · rename_i e; rw [ite_eq_left e] at c4; exact c4
  rename_i e;rw [ite_eq_right e] at c4;exact c4
theorem visit (ha : Range k a) (ok : Good (model a) a k H)
    (c : check B k d W = true) (hi : i<a) :
    ∃ u, witness W a k i u (eval (tape B a) k H i (seed d a)) H := by
  induction i with
  | zero =>
    obtain ⟨⟨l,r,h⟩,_,w⟩ := ha
    have m := atIndex ((Bool.and_eq_true _ _).mp c).1 (show (a-22)/2<16 by omega)
    dsimp only at m
    rw [show 22+2*((a-22)/2)=a by omega] at m
    rcases (Bool.or_eq_true _ _).mp m with z|v
    · simp only [decide_eq_true_eq] at z
      omega
    simp only [present,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨1,v.1,matched v.2⟩
  | succ i ih =>
    obtain ⟨u,s⟩ := ih (by omega)
    have n := reach ha ok c (show i<a by omega) s
    dsimp only at n
    rw [ite_eq_right (show a-i≠1 by omega)] at n
    simp only [present,Bool.and_eq_true,decide_eq_true_eq] at n
    have m := matched n.2
    refine ⟨_,n.1,?_,m.2.1,?_⟩
    · rw [age,←s.2.1]
      exact m.1
    intro l hl
    change l<6 at hl
    refine (m.2.2 l hl).trans ?_
    dsimp only
    rw [nextMin,low,s.2.2.2 l hl]
    split <;> split <;> first | rfl | omega

theorem sound (c : check B k d W = true) : DomainOK B k d := by
  intro a ha H ok
  have := ha.1.1
  have hi : a-1<a := by omega
  obtain ⟨u,s⟩ := visit ha ok c hi
  have n := reach ha ok c hi s
  dsimp only at n
  rw [ite_eq_left (show a-(a-1)=1 by omega)] at n
  have zero : min (digit (row (W (a-(a-1)) (min 5 (a-1))) u) 0) (H (a-1)-k)=0 := by
    rw [s.2.2.2 0 (show 0<6 by decide)]
    dsimp only
    obtain ⟨x,hx,eq,_⟩ := ok.2.2.2.2.1
    by_cases lt : x<a-1
    · have := low_le (H:=H) (k:=k) lt (Nat.zero_le x)
      omega
    have : x=a-1 := by omega
    subst x
    omega
  rw [ite_eq_left zero, show a-1+1=a by omega] at n
  exact eq_of_beq n

#print axioms sound
end Interval.Rotor.Weft.Witness
