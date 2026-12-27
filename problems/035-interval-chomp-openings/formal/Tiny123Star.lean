import Tiny123Flat
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

theorem star (s : Size a r)
    (h : ∀ z,P z ↔ (z<r ∧ z≠1) ∨ z=a ∨ z=2*a-1) : Calm a P := by
  have :=s.low;have :=s.row;have :=s.parity
  apply defend (fun _=>⟨0,by omega,(h _).mpr (by omega)⟩)
  intro x p
  rw [h] at p
  obtain ⟨y,t,e⟩ : ∃ y t, (t=0 ∧ ((x=0 ∧ y=2*a-1) ∨ (y=0 ∧ x=2*a-1))) ∨
      (2≤t ∧ t<r ∧ ((x=t ∧ y=a) ∨ (x=a ∧ y=t))) := by
    by_cases u : x=0
    · exact ⟨2*a-1,0,by omega⟩
    by_cases u : x=2*a-1
    · exact ⟨0,0,by omega⟩
    by_cases u : x=a
    · exact ⟨2,2,by omega⟩
    exact ⟨a,x,by omega⟩
  have g z : duo a 3 P x y z ↔ z<r ∧ z≠1 ∧ z≠t := by
    unfold duo cut D
    rw [h]
    omega
  refine ⟨y,⟨(h _).mpr (by omega),by unfold D;omega⟩,flat
    (rowSafe (x:=1) (y:=t) s.low (fun z l b c=>(g _).mpr (by omega)))
    (fun z u=>by rw [g] at u;omega) ?_⟩
  have z:=removeTwo (P:=fun z=>z<r) (x:=1) (y:=t)
    (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _)
    (by omega) (Nat.le_refl (a+0))
  rw [popEq (Q:=duo a 3 (fun z=>z<r) 1 t)]
  · rw [Gap.add (fun z=>z<r) (j:=r) (by omega) (by omega),
      popfull (P:=fun z=>z<r) (by intro i g l; exact l),pop0 (P:=fun z=>z<r) (by intro i g l;omega)] at z
    rw [Nat.add_zero a] at z
    omega
  intro i l u
  rw [g]
  unfold duo cut D
  omega

#print axioms star
end
end Interval.Tiny

