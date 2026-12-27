module

public import Lemma034.TailFight

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W : Pool} {m N x y p q i j k z t h : Nat}
variable {D : Bool → Pool} {b : Bool} {l : List Nat}

def spill (S : Pool) (m : Nat) (U : Pool) (x : Nat) :=
  High S U x ∧ above S m x

def special (S : Pool) (m : Nat) (U : Pool) (x : Nat) :=
  High S U x ∧ ¬ above S m x

def gap (S : Pool) (m : Nat) (U : Pool) (x i : Nat) :=
  special S m U i ∧ ¬above S x i

def Tested (S : Pool) (m : Nat) (U : Pool) := ¬Losing S (remove S U m)

theorem high_ge (g : Numerical S m) (d : Down S U N) (c : High S U i) :
    2*m≤i := by
  apply Nat.le_of_not_gt
  intro u
  refine c.2 ⟨⟨d.sub c.1.1,c.1.2⟩,?_⟩
  intro j k a b e
  by_cases l : j=0
  · exact .inl l
  by_cases r : k=0
  · exact .inr r
  have := g.least ⟨a,l⟩
  have := g.least ⟨b,r⟩
  omega

theorem shallow (g : Numerical S m) (d : Down S U N) (c : N≤3*m) : Row S U := by
  rintro i j a b ⟨z,f,e⟩
  by_cases l : z=0
  · omega
  have := high_ge g d a
  have := g.least ⟨f,l⟩
  have := d.bd b.1.1
  omega

theorem lower_unchanged (g : Numerical S m) (d : Down S U N) (i : High S U x) :
    low S (remove S U x)=low S U := unchanged g ⟨d.sub i.1.1,i.1.2⟩ i.2 _

theorem upper_minus (g : Numerical S m) (r : Row S U)
    (a : High S U x) (i : Nat) : High S (remove S U x) i ↔ High S U i ∧ i≠x := by
  rw [high_after]
  exact ⟨fun t => ⟨t.1,fun k => t.2 (k ▸ refl g _)⟩,fun t => ⟨t.1,fun h =>
    t.2 (r _ _ a t.1 h).symm⟩⟩

theorem upper_lost (g : Numerical S m) (d : Down S U N) (r : Row S U) (a : High S U x) :
    num N (High S U)=num N (High S (remove S U x))+1 :=
  take_one (d.bd a.1.1) a fun i _ => upper_minus g r a i

theorem split_high (S U : Pool) (m N : Nat) :
    num N (spill S m U)+num N (special S m U) = num N (High S U) :=
  splitNum N (High S U) (above S m)

def trigger (S : Pool) (m N x : Nat) :=
  Atom S x ∧ x≠m ∧ x%2=0 ∧ Clears S N x

theorem trigger.bounded (u : trigger S m N x) (r : Rail S m N) : x<N := by
  apply Nat.lt_of_not_ge
  intro h
  exact u.2.1 (under u.1 r.g.basic (r.early _ h))

theorem cleared (g : Numerical S m) (q : Clears S N x) : Down S (apery S x) N where
  bd v := Nat.lt_of_not_ge fun t => v.2 (q _ t)
  sub v := v.1
  pred a c v := ⟨a,fun b => c.2 (chain g b v)⟩

end Chomp.Fence
