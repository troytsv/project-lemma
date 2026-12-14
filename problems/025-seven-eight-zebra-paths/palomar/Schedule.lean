module

public import Widths

@[expose] public section


namespace ZebraWidths
open Finset Zebra Splice

/- Read C left to right, D right to left and E left to right. The
   three rows then form a single alternating list, even at its joins. -/
def snake {n : ℕ} (v : Cell 7 n) : ℕ :=
  if v.1.val = 2 then v.2.val
  else if v.1.val = 3 then 2*n-1-v.2.val else 2*n+v.2.val

theorem snakeInfo {n : ℕ} {v : Cell 7 n} (h : v ∈ middle n) :
    snake v < 3*n ∧ snake v % 2 = col v := by
  simp [middle,Fin.ext_iff] at h
  unfold snake col
  split_ifs <;> omega

theorem mono {n k : ℕ} (g : Fin k → Cell 7 n) (one : Function.Injective g)
    (good : ∀ j, g j ∈ middle n) (b : ℕ) (shade : ∀ j, col (g j) = b) :
    k ≤ (3*n+1-b)/2 := by
  let num (j : Fin k) : Fin ((3*n+1-b)/2) :=
    ⟨snake (g j)/2,by have := snakeInfo (good j); have := shade j; omega⟩
  have inj : Function.Injective num := by
    intro i j eq
    have u := congrArg Fin.val eq
    change snake (g i)/2 = snake (g j)/2 at u
    have eqs : snake (g i) = snake (g j) := by
      have := snakeInfo (good i); have := snakeInfo (good j)
      have := shade i; have := shade j; omega
    have l := good i
    have r := good j
    simp [middle,Fin.ext_iff] at l r
    apply one
    unfold snake at eqs
    split_ifs at eqs <;> apply Prod.ext <;> apply Fin.ext <;> omega
  simpa using Fintype.card_le_of_injective num inj

/-- The pairing argument of 024, now counting an unbalanced cover. -/
theorem schedule (n : ℕ) (hn : 8 ≤ n) (f : Fin (6*n) → Fin 7 × Fin n)
    (ok : Physical.valid f) (i : Fin (6*n)) :
    (2 ≤ (f i).1.val ∧ (f i).1.val ≤ 4) ↔
    (i.val < 2*((3*n + col (f ⟨0,by omega⟩))/2) ∧ i.val%2=1) ∨
    (2*((3*n + col (f ⟨0,by omega⟩))/2) ≤ i.val ∧ i.val%2=0) := by
  have p := (Physical.samePath f).mpr ok
  let z : Fin (6*n) := ⟨0,by omega⟩
  let b := col (f z)
  have rb : b ≤ 1 := by unfold b col; omega
  let t := 2*((3*n+b)/2)
  have eq : (2 ≤ (f i).1.val ∧ (f i).1.val ≤ 4) ↔ f i ∈ middle n := by
    simp [middle,Fin.ext_iff]; omega
  rw [eq]
  have hit (x y : Cell 7 n) (e : Move x y) : x ∈ middle n ∨ y ∈ middle n := by
    let d := fun (a b : ℕ) => max a b - min a b
    change (d x.1.val y.1.val = 2 ∧ d x.2.val y.2.val = 3) ∨
      (d x.1.val y.1.val = 3 ∧ d x.2.val y.2.val = 2) at e
    unfold d at e
    simp [middle,Fin.ext_iff]
    omega
  have count : (middle n).card = 3*n := by
    rw [middle,card_product,card_univ,Fintype.card_fin]; congr
  have len : 6*n = 2*(middle n).card := by omega
  have color (k : ℕ) (hk : k < 6*n) :
      if k%2 = 0 then col (f ⟨k,hk⟩) = b else col (f ⟨k,hk⟩) + b = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have less : k < 6*n := by omega
      have flip' := Splice.flip _ _ (p.2 ⟨k,less⟩ ⟨k+1,hk⟩ rfl)
      specialize ih less
      split_ifs at ih ⊢ <;> omega
  have place (a : Fin (6*n)) (ha : f a ∈ middle n) :
      (a.val < t ∧ a.val%2=1) ∨ (t ≤ a.val ∧ a.val%2=0) := by
    by_cases even : a.val%2=0
    · right; refine ⟨?_,even⟩
      let pick (j : Fin (3*n-a.val/2)) : Fin (6*n) := ⟨a.val+2*j.val,by omega⟩
      have h : ∀ j, f (pick j) ∈ middle n := by
        intro j
        let y : Fin (6*n) := ⟨(pick j).val+1,by simp only [pick]; omega⟩
        rcases hit _ _ (p.2 (pick j) y rfl) with good|bad
        · exact good
        · exact False.elim (SixCenter.switch p _ hit len even (by simp only [y,pick]; omega)
            (by simp only [y,pick]; omega) ha bad)
      have bound := mono (f ∘ pick) (p.1.comp (by intro x y e; have := congrArg Fin.val e; simp only [pick] at this; exact Fin.ext (by omega))) h b
      have le := bound (by
        intro j
        have c := color _ (pick j).isLt
        rw [ite_eq_left (by simp only [pick]; omega)] at c
        exact c)
      unfold t; omega
    · left; refine ⟨?_,by omega⟩
      let pick (j : Fin (a.val/2+1)) : Fin (6*n) := ⟨2*j.val+1,by omega⟩
      have h : ∀ j, f (pick j) ∈ middle n := by
        intro j
        let y : Fin (6*n) := ⟨2*j.val,by omega⟩
        rcases hit _ _ (p.2 y (pick j) rfl) with bad|good
        · exact False.elim (SixCenter.switch p _ hit len (by simp only [y]; omega) (by omega)
            (by simp only [y]; omega) bad ha)
        · exact good
      have bound := mono (f ∘ pick) (p.1.comp (by intro x y e; have := congrArg Fin.val e; simp only [pick] at this; exact Fin.ext (by omega))) h (1-b)
      have le := bound (by
        intro j
        have c := color _ (pick j).isLt
        rw [ite_eq_right (by simp only [pick]; omega)] at c
        change col (f (pick j)) + b = 1 at c
        simp only [Function.comp_apply]; omega)
      unfold t; omega
  change f i ∈ middle n ↔ (i.val < t ∧ i.val%2=1) ∨ (t ≤ i.val ∧ i.val%2=0)
  refine ⟨place i,?_⟩
  rintro (⟨h,e⟩|⟨h,e⟩)
  · let a : Fin (6*n) := ⟨i.val-1,by omega⟩
    rcases hit _ _ (p.2 a i (by simp only [a]; omega)) with bad|good
    · have := place a bad; simp only [a] at this; omega
    · exact good
  · let a : Fin (6*n) := ⟨i.val+1,by omega⟩
    rcases hit _ _ (p.2 i a rfl) with good|bad
    · exact good
    · have := place a bad; simp only [a] at this; omega

#print axioms schedule
end ZebraWidths
