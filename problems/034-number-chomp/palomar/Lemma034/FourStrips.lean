module

public import Lemma034.FourMeet

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f : Nat → Nat}
variable {Q : Quad} {Bv : Nat → Quad} {F : Nat → Nat → Nat}

def strip (R : Pool) (d w x : Nat) (l : List Nat) (p : Nat) : Pool :=
  fun j => current R x l (d+p+j) ∧ j<w

theorem shortStrip (a : p+w≤h) :
    num w (strip R d w x l p) + num (d+h) (last R d x l (p+w)) =
    num (d+h) (last R d x l p) := by
  have c : num (d+h) (shift (d+p) (strip R d w x l p))=num w (strip R d w x l p) :=
    shift_count (by omega) (fun _ _ => Iff.rfl) (fun _ e => e.2)
  rw [←c]
  apply Garden.add2
  · rintro i ⟨j,⟨_,v⟩,u⟩ ⟨_,e⟩
    omega
  intro i
  constructor
  · rintro ⟨v,e⟩
    by_cases z : d+(p+w)≤i
    · exact .inr ⟨v,z⟩
    exact .inl ⟨i-(d+p),⟨by rwa [show d+p+(i-(d+p))=i by omega],by omega⟩,by omega⟩
  rintro (⟨j,⟨v,_⟩,rfl⟩|⟨v,b⟩)
  · exact ⟨v,by omega⟩
  exact ⟨v,by omega⟩

theorem sameStrip (full : ∀ i, d≤i → R i) (s : Clean R d h Q f x l) :
    num Q.w (strip R d Q.w x l Q.a) = num Q.w (strip R d Q.w x l Q.b) := by
  apply counted
  intro i e
  unfold strip
  rw [live (full (d+Q.a+i) (by omega)),live (full (d+Q.b+i) (by omega))]
  exact and_congr_left' ⟨fun u t a b => u _ a (((s t a).strips _ e).mpr b),
    fun u t a b => u _ a (((s t a).strips _ e).mp b)⟩
end Chomp.Marks4
