import CoastPassLongPair
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
theorem Long.loss (s:Bounds a c k n) (h:Long a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  induction t:count P (6*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l:x<4*a-n
    · exact before s h.f (fun _ l u=>h.lowQ s l u) _ l ⟨p,d⟩
    by_cases b:x≤4*a
    · exact (high s h.f h.full x (by omega) b).reject ⟨p,d⟩
    by_cases u:x≤5*a
    · exact h.small s (by omega) u ⟨p,d⟩
    have ux:=h.cap _ p
    have go(y)(ly:5*a<y)(q:P y)(ne:y≠x)
        (g:P (5*a) → ∀ z,5*a+n≤z → P z → z=x ∨ z=y) : False := by
      obtain ⟨q',r⟩:=h.exchange s (by omega) ly p q ne g
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact (recursion.mp d).2 ⟨_,q',ih _ (t ▸ dec) r rfl⟩
    by_cases b:P (5*a)
    case neg =>
      obtain ⟨y,v,w,q,ne⟩:=popOther (by omega) (by omega) p (h.parityB.mpr b)
      exact go _ v q ne (fun p=>False.elim (b p))
    by_cases z:5*a+n≤x
    · obtain ⟨q,g⟩:=h.endB b x z p
      exact go _ (by omega) q (by omega) (fun _ y l q=>.inl (g _ l q))
    by_cases w:∃ y,5*a+n≤y ∧ P y
    · obtain ⟨y,l,q⟩:=w
      exact go _ (by omega) q (by omega) (fun _ v l' r=>.inr ((h.endB b _ l q).2 _ l' r))
    have vn(z)(l:5*a+n≤z):¬P z:=fun p=>w ⟨_,l,p⟩
    by_cases f:∃ y,5*a<y ∧ P y ∧ y≠x
    · obtain ⟨y,l,q,ne⟩:=f
      exact go _ l q ne (fun _ v l r=>False.elim (vn _ l r))
    have q:P (5*a+1) → x=5*a+1 :=fun p=>Classical.byContradiction (fun n=>f ⟨_,by omega,p,Ne.symm n⟩)
    exact ((h.block s b (by omega) (by omega) p vn q).flip (by unfold D;omega)).reject ⟨p,d⟩
#print axioms Long.loss
end Bay
end
end Screen.Coast
