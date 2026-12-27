module

public import Proof.Motifs

@[expose] public section

namespace Thin.Gem
variable {r i : Int}

-- Use the smaller coordinate as the index. When i = r the diagonal
-- consists of its first site alone, with no outgoing step.
theorem even_L (_hr : 3 ≤ r) (par : r%2=0) (lo : 0 ≤ i) (hi : i ≤ r) :
    Arc r (eLow r i) absent (.base (i,0)) (.base (r,r-i)) := by
  refine spine (h:=r-i) (fun z => (i+z,z)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega
  · intro u v e
    exact congrArg Prod.snd e
  · intro p
    constructor
    · intro m
      unfold eLow matrix at m
      exact ⟨p.2,by omega,by omega,by apply Prod.ext <;> omega⟩
    rintro ⟨z,a,b,rfl⟩
    simp only [eLow,matrix]
    omega
  · intro z _ _
    simp only [source,ite_eq_left par]
    omega
  intro z _ _
  rw [ahead,ite_eq_left par]
  apply Prod.ext <;> omega

theorem even_H (_hr : 3 ≤ r) (par : r%2=0) (lo : 0 ≤ i) (hi : i ≤ r) :
    Arc r (eHigh r i) absent (.base (0,i)) (.base (r-i,r)) := by
  refine spine (h:=r-i) (fun z => (z,i+z)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega
  · intro u v e
    exact congrArg Prod.fst e
  · intro p
    constructor
    · intro m
      unfold eHigh matrix at m
      exact ⟨p.1,by omega,by omega,by apply Prod.ext <;> omega⟩
    rintro ⟨z,a,b,rfl⟩
    simp only [eHigh,matrix]
    omega
  · intro z _ _
    simp only [source,ite_eq_left par]
    omega
  intro z _ _
  rw [ahead,ite_eq_left par]
  apply Prod.ext <;> omega

-- The colour decides whether ahead increases the column or the row.
theorem odd_L (hr : 3 ≤ r) (par : r%2=1) (lo : 0 ≤ i) (hi : 2*i < r) :
    Arc r (oLow r i) absent (.base (r-2*i,0)) (.base (r-1-2*i,r)) := by
  have odd : ¬ r%2=0 := by omega
  have color (z : Int) : ¬ (r-2*i-z%2+z)%2=0 := by omega
  refine spine (h:=r) (fun z => (r-2*i-z%2,z))
    (Int.le_trans (by decide : (0:Int) ≤ 3) hr) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega
  · intro u v e
    exact congrArg Prod.snd e
  · intro p
    constructor
    · intro m
      unfold oLow matrix at m
      exact ⟨p.2,by omega,by omega,by apply Prod.ext <;> omega⟩
    rintro ⟨z,a,b,rfl⟩
    simp only [oLow,matrix]
    omega
  · intro z _ _
    rw [source,ite_eq_right odd,ite_eq_right (color z)]
  intro z _ _
  rw [ahead,ite_eq_right odd,ite_eq_right (color z)]
  apply Prod.ext <;> omega

theorem odd_H (hr : 3 ≤ r) (par : r%2=1) (lo : 0 ≤ i) (hi : 2*i < r) :
    Arc r (oHigh r i) absent (.base (0,2*i)) (.base (r,2*i+1)) := by
  have odd : ¬ r%2=0 := by omega
  have color (z : Int) : (z+(2*i+z%2))%2=0 := by omega
  refine spine (h:=r) (fun z => (z,2*i+z%2))
    (Int.le_trans (by decide : (0:Int) ≤ 3) hr) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Prod.ext <;> omega
  · apply Prod.ext <;> omega
  · intro u v e
    exact congrArg Prod.fst e
  · intro p
    constructor
    · intro m
      unfold oHigh matrix at m
      exact ⟨p.1,by omega,by omega,by apply Prod.ext <;> omega⟩
    rintro ⟨z,a,b,rfl⟩
    simp only [oHigh,matrix]
    omega
  · intro z _ _
    rw [source,ite_eq_right odd,ite_eq_left (color z)]
  intro z _ _
  rw [ahead,ite_eq_right odd,ite_eq_left (color z)]
  apply Prod.ext <;> omega

end Thin.Gem
