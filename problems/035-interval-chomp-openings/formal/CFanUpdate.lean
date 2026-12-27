import CFanStart
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem xorCount {b : Bool} (h : b=true ↔ w%2 ≠ y) (small : y≤1) :
    (b != present P x)=true ↔ (w+bit P x)%2≠y := by
  cases b <;> rcases digit P x with ⟨m,t⟩|⟨m,t⟩ <;>
    simp [present,m,t] at h ⊢ <;> omega

variable {s : FState}
theorem Reads.highStep (h : Reads a p i P s) :
    (s.high != present P i)=true ↔ pop P 0 (i+1)%2≠bit P (a-1) := by
  rw [popAdd P (by omega)]
  exact xorCount h.hi (by rcases digit P (a-1) with u|u <;> omega)
theorem Reads.lowStep (h : Reads a p i P s) :
    (s.low != present P (a+i))=true ↔ pop P a (a+(i+1))%2=1 := by
  rw [←Nat.add_assoc, popAdd P (by omega)]
  have k := xorCount (x:=a+i) (P:=P) (w:=pop P a (a+i)) (b:=s.low)
    (y:=0) (by rw [h.bot]; omega) (by decide)
  rw [k]; omega

/-- The parity alarm after consuming this column is precisely the
    witness with t = i+1, measured on the actual board. -/
theorem Reads.alarm (h : Reads a p i P s) :
    ((s.parity == decide (i%2=1)) && !(s.high != present P i) &&
    !(s.low != present P (a+i))) = true ↔ witness a (i+1) P := by
  have k : (s.parity == decide (i%2=1))=true ↔
      (i+1+pop P (a-3) (a-1))%2=1 := by
    have l := h.par
    cases e : s.parity <;> simp [e] at l ⊢ <;> omega
  simp only [Bool.and_eq_true,k,Bool.not_eq_true',←Bool.not_eq_true,
    h.highStep,h.lowStep,witness]
  omega

theorem extRight {Q : Pos} {b : Bool} (h : b=true → ∃ j,j<i ∧ Q j) 
    (v : b=true ∨ Q i) : ∃ j,j<i+1 ∧ Q j := by
  rcases v with v|v
  · obtain ⟨j,u,e⟩ := h v; exact ⟨j,by omega,e⟩
  exact ⟨i,by omega,v⟩

theorem Reads.newGap (h : Reads a p i P s) :
    (s.gapX || !present P i)=true ↔ ∃ j,j<i+1 ∧ ¬P j := by
  simp only [Bool.or_eq_true,Bool.not_eq_true',absent_iff]
  constructor
  · exact extRight (Q:=fun j=>¬P j) h.gone.mp
  rintro ⟨j,b,c⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|u
  · exact .inr c
  exact .inl (h.gone.mpr ⟨j,u,c⟩)

end
end Current.Fan
