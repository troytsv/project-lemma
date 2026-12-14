module

public import Kumar6
public import Kumar8

@[expose] public section


namespace Physical

/-- A rectangle, with no designated end cells, read independently by squared distance. -/
def step {h w : ℕ} (x y : Fin h × Fin w) : Prop :=
  ((x.1.val : ℤ) - y.1.val)^2 + ((x.2.val : ℤ) - y.2.val)^2 = 13

def valid {h w t : ℕ} (f : Fin t → Fin h × Fin w) : Prop :=
  Function.Injective f ∧ ∀ i j, i.val + 1 = j.val → step (f i) (f j)

def existsPath (h w t : ℕ) : Prop := ∃ f : Fin t → Fin h × Fin w, valid f

private theorem offsets (x y : ℤ) : x^2 + y^2 = 13 ↔
    ((x = 2 ∨ x = -2) ∧ (y = 3 ∨ y = -3)) ∨
    ((x = 3 ∨ x = -3) ∧ (y = 2 ∨ y = -2)) := by
  constructor
  · intro h
    have bound (a b : ℤ) (e : a^2 + b^2 = 13) : -3 ≤ a ∧ a ≤ 3 := by
      have lo : -4 < a := by
        by_contra! hn
        nlinarith [sq_nonneg b]
      have hi : a < 4 := by
        by_contra! hn
        nlinarith [sq_nonneg b]
      omega
    have ⟨xl,xu⟩ := bound x y h
    have ⟨yl,yu⟩ := bound y x (by rw [add_comm]; exact h)
    interval_cases x <;> interval_cases y <;> norm_num at *
  · rintro ((⟨rfl|rfl,rfl|rfl⟩)|(⟨rfl|rfl,rfl|rfl⟩)) <;> norm_num

private theorem abs_eq (a b d : ℕ) :
    max a b - min a b = d ↔ ((a:ℤ) - b = d ∨ (a:ℤ) - b = -(d:ℤ)) := by omega

theorem sameStep {h w : ℕ} (a b : Fin h × Fin w) : Zebra.Move a b ↔ step a b := by
  change ((max a.1.val b.1.val - min a.1.val b.1.val = 2 ∧
           max a.2.val b.2.val - min a.2.val b.2.val = 3) ∨
          (max a.1.val b.1.val - min a.1.val b.1.val = 3 ∧
           max a.2.val b.2.val - min a.2.val b.2.val = 2)) ↔ _
  simp only [abs_eq,step,offsets]
  norm_num

theorem samePath {h w t : ℕ} (f : Fin t → Fin h × Fin w) :
    Zebra.IsPath Zebra.Move f ↔ valid f := by
  constructor
  · exact fun p => ⟨p.1, fun i j h => (sameStep _ _).mp (p.2 i j h.symm)⟩
  · exact fun p => ⟨p.1, fun i j h => (sameStep _ _).mpr (p.2 i j h.symm)⟩

theorem sameDomain (h w t : ℕ) : existsPath h w t ↔ Zebra.HasZebraPath h w t :=
  exists_congr fun f => (samePath f).symm

theorem reverse {h w t : ℕ} {f : Fin t → Fin h × Fin w} (p : valid f) :
    valid (fun i : Fin t => f i.rev) := by
  constructor
  · intro i j e
    exact Fin.rev_injective (p.1 e)
  · intro i j hij
    have h := p.2 j.rev i.rev (by simp only [Fin.val_rev]; omega)
    exact (sameStep _ _).mp (Zebra.move_symm ((sameStep _ _).mpr h))

theorem swap {h w t : ℕ} {f : Fin t → Fin h × Fin w} (p : valid f) :
    valid (fun i => (f i).swap) := by
  constructor
  · intro i j e
    exact p.1 (by simpa using congrArg Prod.swap e)
  · intro i j hij
    unfold step
    rw [add_comm]
    exact p.2 i j hij

theorem transpose (h w t : ℕ) : existsPath h w t ↔ existsPath w h t := by
  constructor <;> rintro ⟨f,hf⟩ <;> exact ⟨_,swap hf⟩

theorem six (t : ℕ) : existsPath 6 20 t ↔ t ≤ 117 :=
  (sameDomain _ _ _).trans (Zebra.Kumar6.possible _)

theorem eight (t : ℕ) : existsPath 8 15 t ↔ t ≤ 111 :=
  (sameDomain _ _ _).trans (Zebra.Kumar8.possible _)

theorem twenty (t : ℕ) : existsPath 20 6 t ↔ t ≤ 117 :=
  (transpose _ _ _).trans (six t)

theorem fifteen (t : ℕ) : existsPath 15 8 t ↔ t ≤ 111 :=
  (transpose _ _ _).trans (eight t)

#print axioms sameStep
#print axioms samePath
#print axioms sameDomain
#print axioms reverse
#print axioms transpose
#print axioms six
#print axioms eight
#print axioms twenty
#print axioms fifteen
end Physical
