import EvenCore
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

theorem tallyPlus (h : x<n) (e : ¬Q x) :
    tally n (fun z => z=x ∨ Q z) P=bit P x + tally n Q P := by
  by_cases p : P x
  · have d := popDrop (P:=fun z => (z=x ∨ Q z) ∧ P z) (Q:=fun z => Q z ∧ P z)
      (Nat.zero_le x) h ⟨.inl rfl,p⟩ (by
        intro z l u
        by_cases q : z=x
        · subst z; simp [e]
        simp [q])
    rw [bit1 p,Nat.add_comm]; exact d.symm
  rw [bit0 p,Nat.zero_add]
  apply popEq; intro z _ _
  by_cases q : z=x
  · subst z; simp [p]
  simp [q]

theorem tallyReserve (g : Grid a c k d) (range : d≤t ∧ t≤k) :
    tally (4*a+t) (reserve a k t) P =
      bit P (X a k)+bit P (Y a)+(if t+1=k then bit P (Z a t) else 0) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  unfold reserve
  rw [tallyPlus (by unfold X; omega) (by unfold X Y Z; omega),
      tallyPlus (by unfold Y; omega) (by unfold Y Z; omega),Nat.add_assoc]
  apply congrArg
  apply congrArg
  unfold tally
  by_cases e : t+1=k
  · rw [ite_eq_left e]
    by_cases p : P (Z a t)
    · rw [bit1 p]
      exact popSingle (Nat.zero_le _) (by unfold Z; omega) ⟨⟨e,rfl⟩,p⟩ (fun _ _ _ w => w.1.2)
    rw [bit0 p]; exact pop0 (by rintro z _ _ ⟨⟨_,rfl⟩,u⟩; exact p u)
  rw [ite_eq_right e]; exact pop0 (fun _ _ _ u => e u.1.1)

def tail (a c t : Nat) (P : Board) := pop P (4*a+t+1-c) (4*a+t)

theorem tallyStrip : tally (4*a+t) (strip a c t) P = tail a c t P := by
  by_cases e : 4*a+t+1-c≤4*a+t
  · apply Gap.intervalPop _ _ (Nat.zero_le _) (Nat.le_refl _)
    intro z _ _; unfold strip
    exact and_comm
  have h : c=0 := by omega
  unfold tally tail
  rw [pop0 (by intro z l u p; have := p.1; unfold strip at *; omega),
      pop0 (by intro; omega)]

theorem Core.loss (g : Grid a c k d) (s : Core a c k d t P) (lt : t<k) :
    Loss a c off P ↔
      (bit P (X a k)+bit P (Y a)+(if t+1=k then bit P (Z a t) else 0))%2=0 ∧
      tail a c t P%2=0 := by
  have b : bounded P := by
    have := g.row
    refine ⟨4*a+t,?_⟩
    intro z p
    by_cases h : z<3*a+k
    · omega
    exact (s.above z (by omega) p).2
  rw [(trial g ⟨s.range.1,lt⟩).loss s b,tallyReserve g s.range,tallyStrip]

theorem preserveTail (g : Grid a c k d) :
    tail a c t (cut a c P (2*a+t))=tail a c t P := by
  have := g.row; have := g.four; have := g.wide
  apply popEq
  intro z l h
  exact and_iff_left (by unfold D; omega)

end
end EvenBase
