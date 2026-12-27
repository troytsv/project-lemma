import Only

namespace CheckBlind
open Physical

/- The original board has exactly the positive sums of generators.
   R only sees the last number x. Neither legality in the opposite
   direction nor R(R(x))=x is included as a hypothesis. -/
inductive Always (a c : Nat) (R : Nat → Nat) : (Nat → Prop) → Prop where
  | answer {P : Nat → Prop}
      (legal : ∀ x, P x → take a c P x (R x))
      (again : ∀ x, P x → Always a c R (take a c (take a c P x) (R x))) :
      Always a c R P

variable {a c : Nat} {P : Nat → Prop} {R : Nat → Nat}

theorem plays (u : Always a c R P) : Lost a c P := by
  induction u with
  | answer l _ ih => exact .play (fun x _ => R x) l ih

theorem bridge (lt : c<a) :
    Always a c R P ↔ Fixed.React a c R P := by
  constructor
  · intro e
    induction e with
    | answer l _ ih =>
      apply Fixed.React.turns
      · intro x h; exact (Fixed.same lt _ x) ▸ l x h
      · intro x h; simpa only [Fixed.same lt] using ih x h
  intro e
  induction e with
  | turns l _ ih =>
    apply Always.answer
    · intro x h; rw [Fixed.same lt]; exact l x h
    · intro x h; rw [Fixed.same lt,Fixed.same lt]; exact ih x h

theorem original (lt : c<a) : Board a c=Fixed.init a c := by
  funext x; apply propext
  exact and_congr_right fun _ => (Physical.monoid lt).symm

theorem raw : ∀ a c x : Nat, 0<c → c<a →
    ((0<x ∧ ∃ L : List Nat, L.sum=x ∧ ∀ g ∈ L, a≤g ∧ g≤2*a-c) ∧
       (∃ R : Nat → Nat, Always a c R (take a c (Board a c) x)) ↔
      a%2=1 ∧ c%2=1 ∧ a≤x ∧ x+c≤2*a ∧ x%2=1) := by
  intro a c x hc lt
  change Board a c x ∧ _ ↔ _
  rw [original lt,Fixed.same lt]
  simp only [bridge lt]
  exact Fixed.choose hc lt

theorem second (hc : 0<c) (lt : c<a) :
    (∃ R, Always a c R (Board a c)) ↔ a%2=0 ∧ c=1 := by
  rw [original lt]
  simp only [bridge lt,Fixed.blind lt]
  exact Fixed.original hc lt

theorem ray (hc : 0<c) (lt : c<a) :
    (∃ R, Always a c R (fun _ => True)) ↔ a%2=0 ∧ (c=1 ∨ c%2=0) := by
  simp only [bridge lt,Fixed.blind lt]
  exact Fixed.ray hc lt

theorem involution (lt : c<a) (e : Always a c R P) :
    ∀ x, P x → R (R x)=x :=
  fun _ h => ((bridge lt).mp e).two h

theorem progress (hc : 0<c) (lt : c<a) (ha : a%2=1) (odd : c%2=1)
    (x : Nat) (l : a≤x) (v : x+c≤2*a) (xo : x%2=1) : start a c x := by
  obtain ⟨u,R,q⟩ := (raw a c x hc lt).mpr ⟨ha,odd,l,v,xo⟩
  exact ⟨u,plays q⟩

theorem chomp26 (a : Nat) (h : 39≤a) :
    ¬∃ R, Always a 6 R (take a 6 (Board a 6) (11*a-8)) := by
  intro e
  have r : Interval.Region a 6 := ⟨by omega,by omega,by omega⟩
  have u : Board a 6 (11*a-8) := by
    rw [original (by omega)]
    exact ⟨by omega,(Interval.member r _).mpr (by omega)⟩
  have odd := ((raw a 6 _ (by omega) (by omega)).mp ⟨u,e⟩).2.1
  omega

#print axioms Fixed.force
#print axioms Fixed.works
#print axioms Fixed.blind
#print axioms Fixed.evenGap
#print axioms Fixed.necessary
#print axioms Fixed.staggered
#print axioms CheckBlind.plays
#print axioms CheckBlind.raw
#print axioms CheckBlind.second
#print axioms CheckBlind.ray
#print axioms CheckBlind.involution
#print axioms CheckBlind.progress
#print axioms CheckBlind.chomp26
end CheckBlind
