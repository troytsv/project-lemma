import Tiny123Bridge
import Tiny123Tips
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

variable (s : Size a r) (f : Full a r P)
include s f

theorem Full.row (u : x<a) : P x ↔ x<r := by
  rw [f x (by omega)]
  have :=s.low;omega

theorem Full.form (z : Nat) : P z ↔ z<r ∨ (a≤z ∧ z≤2*a) ∨ (2*a<z ∧ P z) := by
  have :=s.row
  by_cases d : z≤2*a
  · rw [f z d];omega
  exact ⟨fun p=>.inr (.inr ⟨by omega,p⟩),fun w=>w.resolve_left (by omega) |>.resolve_left (by omega) |>.2⟩

theorem Full.base (p : P x) (d : x<a) : Return a P x := by
  have :=s.low;have :=s.row
  have w (z) (h : z<a) := f.row s h
  have u:=(w _ d).mp p
  by_cases t : x=1
  · refine ⟨2*a,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩,star s ?_⟩
    intro z;unfold duo cut D;rw [f.form s z];omega
  by_cases t : x=a-1
  · refine ⟨2,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩, closedFork s.low s.parity ?_⟩
    intro z;unfold duo cut D;rw [f.form s z];omega
  by_cases t : x=0
  · apply drop s w u (by omega : 2<r) (by omega)
    intro z _ g;unfold Gone D;omega
  apply drop s w u (by omega : 0<r) (by omega)
  intro z _ g;unfold Gone D;omega

theorem Full.main (d : a+2≤x) (u : x≤2*a-1) (gap : x=2*a-1 → ¬P (3*a-2)) :
    Calm a (duo a 3 P a x) := by
  have :=s.low;have :=s.row
  refine upper s ?_ ?_ ?_
  · intro z e;unfold duo cut D;rw [f z (by omega)];omega
  · intro z e v
    have q :=v.1.1
    unfold duo cut D at v
    by_cases top : x=2*a-1 ∧ z=3*a-2
    · exact False.elim (gap top.1 (top.2 ▸ q))
    omega
  have m:=removeOne (a:=a) (x:=x) (P:=duo a 3 P a x)
    (by intro z l u;unfold duo cut D;rw [f z (by omega)];omega)
    (by unfold duo cut D;omega) (by omega) (by omega)
  have :=s.parity
  omega

theorem Full.exception (b : 2*a-1=x) (p : P (3*a-2))
    (guard : Safe a (High a P)) (hold : Holds a P) : Return a P x := by
  have :=s.low;have :=s.row
  obtain ⟨t,l,q⟩:=guard (by unfold High;rw [show 2*a+1+(a-3)=3*a-2 by omega];exact p)
  have nz : pop (High a P) 0 (a-3)≠0 := by
    have d:=popDrop (Nat.zero_le _) l q (Q:=fun z=>High a P z ∧ z≠t) (by intros;rfl)
    omega
  obtain ⟨i,_,r',w,first⟩:=popMin nz
  refine ⟨a+i+2,⟨(f _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    tips (F:=True) s (by omega : a+2≤a+i+2) (by omega) ?_⟩
  intro z
  have yes : P (2*a+1+i) := w
  have low : 2*a<z → z<2*a+1+i → ¬P z := by
    intro h u v
    apply first (z-(2*a+1)) (by omega) (by omega)
    unfold High;rw [show 2*a+1+(z-(2*a+1))=z by omega];exact v
  unfold duo cut D;rw [f.form s z,true_and]
  by_cases q : z=2*a+1+i
  · rw [q, and_iff_left yes];omega
  by_cases h : P z
  · have d : ¬ (2*a<z ∧ z<2*a+1+i) := fun e=>low e.1 e.2 h
    have edge : z=4*a-3 → i=0 := by
      intro eq
      have v:=hold (eq ▸ h)
      apply Nat.eq_zero_of_not_pos
      intro ip
      exact first 0 (by omega) ip v
    simp only [h,and_true];omega
  simp only [h,and_false,or_false];omega

#print axioms Full.exception
end
end Interval.Tiny

