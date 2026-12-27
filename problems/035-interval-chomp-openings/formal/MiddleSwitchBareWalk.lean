import MiddleSwitchBareDFA
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


def tally (r t : Nat) := if r≤t then 1 else 0

structure Plain (f : Nat → Joint) (i j b t : Nat) : Prop where
  li : 2≤i
  ij : i<j
  lb : 1≤b
  g : ∀ v, 1≤v → v≤t → f v ∈ glyphs
  q : ∀ v, 1≤v → v≤t → ((f v).q=true ↔ v≠1 ∧ v≠i ∧ v≠j)
  h : ∀ v, 1≤v → v≤t → ((f v).h=true ↔ v≠b)

theorem Plain.next (w : Plain f i j b t) (l : 2≤x) (r : x≤t) :
    tally i x + tally j x = tally i (x-1) + tally j (x-1) + space (f x).q ∧
    tally b x = tally b (x-1) + space (f x).h := by
  have ij :=w.ij
  have q :=w.q x (by omega) r
  have h :=w.h x (by omega) r
  unfold tally
  constructor
  · cases e : (f x).q <;> simp only [e, Bool.false_eq_true, true_iff, false_iff] at q <;>
      simp only [space, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;>
      split <;> split <;> split <;> split <;> omega
  · cases e : (f x).h <;> simp only [e, Bool.false_eq_true, true_iff, false_iff] at h <;>
      simp only [space, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;>
      split <;> split <;> omega

theorem walk (w : Plain f i j b t) (m : Nat) (l : 3+2*m≤t)
    (z : (s,tally i (3+2*m) + tally j (3+2*m),tally b (3+2*m)) ∈ tags) :
    inside f ⟨true,true,true⟩ m s = 1 := by
  induction m generalizing s with
  | zero =>
    rw [inside]
    have miss : (f 1).q=false := Bool.eq_false_iff.mpr fun e=>((w.q 1 (by omega) (by omega)).mp e).1 rfl
    apply last _ (w.g 3 (by omega) (by omega)) (w.g 2 (by omega) (by omega)) (w.g 1 (by omega) (by omega)) miss
    have d :=w.next (x:=3) (by omega) (by omega)
    have e :=w.next (x:=2) (by omega) (by omega)
    rw [show 3-1=2 by omega] at d
    rw [show 2-1=1 by omega] at e
    have li:=w.li;have ij:=w.ij;have lb:=w.lb
    have u : tally b 1 = space (f 1).h := by
      have h:=w.h 1 (by omega) (by omega)
      unfold tally
      cases e : (f 1).h <;> simp only [e,Bool.false_eq_true,true_iff,false_iff] at h <;>
        simp only [space,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;>
        split <;> omega
    have qi : tally i 1 = 0 := ite_eq_right (by omega)
    have qj : tally j 1 = 0 := ite_eq_right (by omega)
    rw [show space (f 3).q + space (f 2).q = tally i 3 + tally j 3 by omega,
      show space (f 3).h + space (f 2).h + space (f 1).h = tally b 3 by omega]
    exact z
  | succ m ih =>
    rw [inside]
    apply ih (by omega)
    apply step _ (w.g _ (by omega) (by omega)) (w.g _ (by omega) (by omega))
    have d:=w.next (x:=3+2*m+2) (by omega) (by omega)
    have e:=w.next (x:=3+2*m+1) (by omega) (by omega)
    rw [show 3+2*m+2-1=3+2*m+1 by omega] at d
    rw [show 3+2*m+1-1=3+2*m by omega] at e
    rw [show 3+2*(m+1)=3+2*m+2 by omega] at z
    rw [show tally i (3+2*m)+tally j (3+2*m) + (space (f (3+2*m+2)).q + space (f (3+2*m+1)).q) =
          tally i (3+2*m+2)+tally j (3+2*m+2) by omega,
        show tally b (3+2*m)+(space (f (3+2*m+2)).h+space (f (3+2*m+1)).h) =
          tally b (3+2*m+2) by omega]
    exact z

#print axioms walk
end
end Screen.Coast.Shear

