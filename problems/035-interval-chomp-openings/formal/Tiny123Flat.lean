import Tiny123Base
import Separate
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

theorem chooseMate (p : P x) (l : b≤x) (u : x<r) (e : pop P b r%2=0) (t : Nat) :
    ∃ y, b≤y ∧ y<r ∧ P y ∧ y≠x ∧ (b≤t → t<r → P t → t=x ∨ t=y) := by
  by_cases v : b≤t ∧ t<r ∧ P t ∧ t≠x
  · exact ⟨t,v.1,v.2.1,v.2.2.1,v.2.2.2,fun _ _ _=>.inr rfl⟩
  obtain ⟨y,i,j,q,d⟩:=popOther l u p e
  exact ⟨y,i,j,q,d,fun a b p=>.inl (Classical.byContradiction fun z=>v ⟨a,b,p,z⟩)⟩

theorem removeTwo (p : P x) (q : P y) (ne : y≠x)
    (l : b≤x) (u : x<r) (v : b≤y) (w : y<r) (d : r≤a+b) :
    pop (duo a 3 P x y) b r + 2 = pop P b r := by
  have z:=popDrop l u p (Q:=cut a 3 P x) (by
    intro t e f;unfold cut D;exact and_congr_right fun _=>by omega)
  have j:=popDrop v w (P:=cut a 3 P x) (Q:=duo a 3 P x y)
    ⟨q,by unfold D;omega⟩ (by intro t e f;unfold duo cut D;exact and_congr_right fun _=>by omega)
  omega

theorem flat (safe : Safe a P) (bound : ∀ z,P z → z<a)
    (e : pop P 0 a%2=0) : Calm a P := by
  induction eq : pop P 0 a using Nat.strongRecOn generalizing P with
  | ind m ih =>
    apply defend safe
    intro x p
    obtain ⟨y,l,u,q,d,pivot⟩:=chooseMate p (Nat.zero_le _) (bound _ p) e (a-3)
    have ux:=bound _ p
    have z:=removeTwo p q d (Nat.zero_le _) ux l u (by omega : a≤a+0)
    refine ⟨y,⟨q,by unfold D;omega⟩,ih _ (by omega : pop (duo a 3 P x y) 0 a < m)
      ?_ (fun _ v=>bound _ v.1.1) (by omega) rfl⟩
    intro v
    have j:=pivot (by omega) (bound _ v.1.1) v.1.1
    exact False.elim (j.elim (fun t=>v.1.2 (.inl t.symm)) (fun t=>v.2 (.inl t.symm)))

theorem rowSafe (low : 10≤a) (h : ∀ z,z<3 → z≠x → z≠y → P z) : Safe a P := by
  intro _
  by_cases t : x≠0 ∧ y≠0
  · exact ⟨0,by omega,h _ (by omega) (by omega) (by omega)⟩
  by_cases t : x≠1 ∧ y≠1
  · exact ⟨1,by omega,h _ (by omega) (by omega) (by omega)⟩
  exact ⟨2,by omega,h _ (by omega) (by omega) (by omega)⟩

theorem drop (s : Size a r) (w : ∀ z,z<a → (P z ↔ z<r))
    (l : x<r) (u : y<r) (ne : y≠x) (wipe : ∀ z,P z → a≤z → Gone a 3 x y z) :
    Return a P x := by
  have :=s.low;have :=s.row;have :=s.parity
  have p:=(w x (by omega)).mpr l
  have q:=(w y (by omega)).mpr u
  refine ⟨y,⟨q,by unfold D;omega⟩,flat (rowSafe (x:=x) (y:=y) s.low ?_) ?_ ?_⟩
  · intro t g h i
    exact ⟨⟨(w t (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z h
    exact Nat.lt_of_not_ge (fun b=>(duo_eq ..).mp h |>.2 (wipe _ h.1.1 b))
  have d:=removeTwo p q ne (Nat.zero_le _) l (Nat.zero_le _) u (by omega : r≤a+0)
  rw [popfull (P:=P) (by intro z _ h; exact (w z (by omega)).mpr h)] at d
  rw [Gap.add _ (j:=r) (by omega) (by omega),pop0 (l:=r) (by
    intro z l h g
    have :=(w _ h).mp g.1.1
    omega)]
  omega

#print axioms drop
end
end Interval.Tiny

