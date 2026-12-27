import GapPassRailLower
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

namespace Rail
variable (s : Bounds a c k n) (p : Form a c n i j P)
include s p

theorem Form.upperPair (l:4*a+2≤x) (u:x<4*a+i) (w:P x) :
    ∃ y, P y ∧ ¬D a c x y ∧ Form a c n i j (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  obtain ⟨z,g,h,q,b⟩:=popOther l (show x<4*a+n+1 by omega) w p.xe
  have e:∃ y, 4*a+2≤y ∧ y<4*a+n+1 ∧ P y ∧ y≠x ∧ (P (4*a+2) → x=4*a+2 ∨ y=4*a+2):=by
    by_cases t:P (4*a+2) ∧ x≠4*a+2
    · exact ⟨_,by omega,by omega,t.1,Ne.symm t.2,by omega⟩
    exact ⟨z,g,h,q,b,fun p=>.inl (Classical.byContradiction (fun h=>t ⟨p,h⟩))⟩
  obtain ⟨y,l',u',v,e,d⟩:=e
  obtain ⟨eq,_,drop⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) w v (Ne.symm e) c
  refine ⟨y,v,by unfold D;omega,CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,?_,
    ⟨⟨p.x,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨p.t,by unfold D;omega⟩,by unfold D;omega⟩,fun _ w=>p.hi _ w.1.1,?_,?_⟩
  · intro z l;rw [eq _ (by omega),p.q _ l]
  · have :=p.xe;have :=drop (4*a+2) (4*a+n+1) l (by omega) l' u' (by omega);omega
  rw [pop0 (by
    intro z a' b' t
    obtain ⟨i₁,i₂⟩:=(Gap.physicalD s.region).mp (show D a c (4*a+2) z by unfold D;omega)
    have f := p.f.ok.2 _ t.1.1 _ (Narrow.prepared s (4*a+2) (by omega)) i₁ i₂
    have h:=d f
    have :=t.1.2;have :=t.2
    rcases h with rfl|rfl
    · exact t.1.2 (by unfold D;omega)
    exact t.2 (by unfold D;omega))]

theorem Form.highPair (l:5*a+2≤x) (u:x<5*a+i) (w:P x) :
    ∃ y, P y ∧ ¬D a c x y ∧ Form a c n i j (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  obtain ⟨y,g,h,q,b⟩:=popOther l (show x<5*a+n+1 by omega) w p.be
  refine ⟨y,q,by unfold D;omega,CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,?_,
    ⟨⟨p.x,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨p.t,by unfold D;omega⟩,by unfold D;omega⟩,fun _ w=>p.hi _ w.1.1,?_,?_⟩
  · intro z l;unfold duo cut D;rw [p.q _ l];omega
  · rw [popEq (Q:=P) (by intro z l u;exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact p.xe
  have t:=popDrop (Q:=cut a c P x) l (show x<5*a+n+1 by omega) w
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have v:=popDrop (Q:=duo a c P x y) g h (show cut a c P x y from ⟨q,by unfold D;omega⟩)
    (fun _ _ _=>and_congr_right fun _=>by unfold D;omega)
  have :=p.be;omega

#print axioms Form.upperPair
#print axioms Form.highPair
end Rail
end
end Screen.Coast.GapPass
