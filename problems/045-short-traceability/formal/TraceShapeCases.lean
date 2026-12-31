import TraceShape

/- A physical five-position test. The direct tie is independent of
   TraceBoundary, the numerical construction, and both growth arguments.
   The second rejection compares it against the characterization. -/
namespace ShortTrace.ShapeCases
set_option autoImplicit false

private def row (a b c d e : Fin 7) : Word 5 7 :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

local instance : DecidableEq (Word 5 7) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨fun h => funext h, fun h i => congrFun h i⟩

def x := row 0 0 0 0 0
def p := row 0 0 1 1 1
def y (d : Fin 7) := row d 1 2 2 2
def w := row 0 3 3 4 4
def book (d : Fin 7) : Code 5 7 :=
  [x,p,y d,row 0 2 2 3 3,w,row 0 4 4 4 5,row 0 5 5 5 6,row 0 6 6 6 6]
def team (d : Fin 7) : Code 5 7 := [p,y d,w]
def z := row 0 0 3 2 2

/-- Relax exactly the comparison in Traces. -/
def Weak (C : Code 5 7) : Prop :=
  ∀ Y : Code 5 7, Y.Nodup → Y ≠ [] → Y.length ≤ 3 → Y ⊆ C →
    ∀ v : Word 5 7, Desc Y v →
      ∀ u ∈ C, u ∉ Y → ∃ f ∈ Y, agree u v ≤ agree f v

private theorem weak_of_two {C : Code 5 7} (lim : TwoMarks C) : Weak C := by
  intro Y _ _ size sub v desc u hu out
  obtain ⟨a,b,h⟩ := lim u hu
  have upper : hits u v ⊆ [a,b] := by
    intro i hi
    obtain ⟨f,hf,e⟩ := desc i
    have ei := scored_iff.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact h i ⟨f,sub hf,fun eq => out (eq ▸ hf),e.trans ei.symm⟩
  have du : (hits u v).Nodup := List.Nodup.sublist List.filter_sublist
    (List.nodup_finRange 5)
  have low : agree u v ≤ 2 := du.length_le_of_subset upper
  have wide : Y.length + ([] : List (Fin 5)).length < 5 := by
    simp only [List.length_nil]
    omega
  obtain ⟨f,hf,i,j,ne,_,_,ei,ej⟩ := parent_pair_off [] wide desc
  have dij : [i,j].Nodup := by simp [ne]
  have lower : [i,j] ⊆ hits f v := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with e | e <;> subst k
    · exact scored_iff.mpr ei
    · exact scored_iff.mpr ej
  exact ⟨f,hf,Nat.le_trans low (dij.length_le_of_subset lower)⟩

theorem positive : (book 0).Nodup ∧ (book 0).length = bound 3 7 ∧ Repeated (book 0) ∧
    ConstantAt (book 0) 0 ∧ SingleOff (book 0) 0 ∧ Traces (book 0) 3 ∧
    Desc (team 0) z ∧ agree x z = 2 ∧ agree (y 0) z = 3 := by
  have common : ConstantAt (book 0) 0 := by unfold ConstantAt; decide +kernel
  have s : SingleOff (book 0) 0 := by unfold SingleOff Mark; decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_,common,s,
    constant_sufficient (by decide) common s,?_,by decide +kernel,by decide +kernel⟩
  · unfold Repeated Mark
    decide +kernel
  · unfold Desc
    decide +kernel

theorem changed_cells : (book 1).Nodup ∧ Repeated (book 1) ∧ TwoMarks (book 1) ∧
    NoConstant (book 1) ∧ ¬ Single (book 1) := by
  refine ⟨by decide +kernel,?_,?_,?_,?_⟩
  · unfold Repeated Mark
    decide +kernel
  · unfold TwoMarks TwoSlots Mark
    decide +kernel
  · unfold NoConstant ConstantAt
    decide +kernel
  · unfold Single Mark
    decide +kernel

/-- The modified code passes the universal weak comparison. The original
    descendant has become a strict-tracing obstruction for the same team. -/
theorem tie : Weak (book 1) ∧ Desc (team 1) z ∧ agree x z = 2 ∧
    (∀ u ∈ team 1, agree u z = 2) ∧ ¬ Traces (book 1) 3 := by
  have made : Desc (team 1) z := by unfold Desc; decide +kernel
  have sx : agree x z = 2 := by decide +kernel
  have sf : ∀ u ∈ team 1, agree u z = 2 := by decide +kernel
  refine ⟨weak_of_two changed_cells.2.2.1,made,sx,sf,?_⟩
  intro tr
  have inside : ∀ f ∈ team 1, f ∈ book 1 := by decide +kernel
  obtain ⟨f,hf,win⟩ := tr (team 1) (by decide +kernel) (by decide +kernel)
    (by decide) (fun _ h => inside _ h) z made x (by decide +kernel) (by decide +kernel)
  rw [sx,sf f hf] at win
  exact Nat.lt_irrefl _ win

/-- A second rejection uses only the characterization and the cell data. -/
theorem by_shape : ¬ Traces (book 1) 3 := by
  obtain ⟨nd,rep,_,nc,ns⟩ := changed_cells
  intro tr
  rcases (secondShape 3 7 (by decide) (by decide) (book 1) nd rep).mp tr with s | ⟨i,ci,_⟩
  · exact ns s
  · exact nc i ci

/-- The unconditional direction must also work with injective positions. -/
theorem short : [x,w].Nodup ∧ ¬ Repeated [x,w] ∧ Traces [x,w] 3 := by
  have nd : [x,w].Nodup := by decide +kernel
  have one : Single [x,w] := by unfold Single Mark; decide +kernel
  refine ⟨nd,?_,secondSuff 3 7 (by decide) (by decide) [x,w] nd (.inl one)⟩
  unfold Repeated Mark
  decide +kernel

end ShortTrace.ShapeCases
