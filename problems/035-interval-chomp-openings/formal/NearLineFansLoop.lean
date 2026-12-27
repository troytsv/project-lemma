import NearLineFansFrame
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

namespace Line

theorem trim (h : Line a c n P) (s : Size a c) (lo : 3*a-3≤x) (ly : 3*a-3≤y)
    (fl : t=16 ∨ t=19 ∨ t=22 ∨ t=28 ∨ t=31)
    (tip : ∀ z,3*a-3≤z → z≤3*a → (tag a n z ∧ z≠x ∧ z≠y ↔ tag a t z))
    (pin : (x=3*a+(c-2) ∨ x=3*a+(c-1) ∨ x≤3*a ∨ 4*a≤x) ∧
      (y=3*a+(c-2) ∨ y=3*a+(c-1) ∨ y≤3*a ∨ 4*a≤y))
    (eq : (x=3*a+(c-2) ∨ y=3*a+(c-2)) ↔ (x=3*a+(c-1) ∨ y=3*a+(c-1)))
    (ev : pop (duo a c P x y) (4*a) (5*a)%2=0) :
    Line a c t (duo a c P x y) := by
  have := s.width; have :=s.offset
  refine ⟨(h.toFrame.keep (by omega)).keep (by omega),fl,?_,?_,?_,?_,?_,fun z g=>h.top z g.1.1,ev⟩
  · exact fun z l r=>⟨⟨h.row _ l r,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l u
    unfold duo cut
    rw [h.third z l u]
    unfold D;omega
  · intro z l u
    unfold duo cut
    rw [h.edge z l u]
    exact Iff.trans (show (tag a n z ∧ ¬D a c x z) ∧ ¬D a c y z ↔ tag a n z ∧ z≠x ∧ z≠y from
      by rw [and_assoc];apply and_congr_right;intro _;unfold D;omega) (tip z l u)
  · exact fun z l u i j=>⟨⟨h.fourth _ l u i j,by unfold D;omega⟩,by unfold D;omega⟩
  · unfold duo cut
    rw [h.lock,and_assoc,and_assoc]
    apply and_congr_right;intro _;unfold D;omega

theorem carry (h : Line a c n P) (s : Size a c)
    (px : P x) (py : P y) (ne : x≠y) (l : 4*a≤x) (r : 4*a≤y) :
    Line a c n (duo a c P x y) := by
  have :=s.width;have :=s.offset;have :=h.top x px;have :=h.top y py
  refine h.trim s (by omega) (by omega) h.flag ?_ (by omega) (by omega) ?_
  · intro z _ u
    exact and_iff_left (by omega)
  have :=dPop (c:=c) (a:=a) (r:=5*a) (by omega) l (by omega) px
  have :=dPop (c:=c) (a:=a) (r:=5*a) (by omega) r (by omega)
    (survives (a:=a) (c:=c) py ne.symm (by omega))
  have :=h.even
  unfold duo;omega

theorem matchPair (h : Line a c n P) (s : Size a c) :
    Line a c n (duo a c P (3*a+(c-2)) (3*a+(c-1))) := by
  have :=s.width;have :=s.offset
  refine h.trim s (by omega) (by omega) h.flag ?_ (by omega) (by omega) ?_
  · intro z _ u
    exact and_iff_left (by omega)
  rw [pop0]
  intro z l u p
  have :=h.top _ p.1.1
  have d:=p.1.2;unfold D at d;omega

theorem matchEnd (h : Line a c n P) (s : Size a c)
    (g : n=31 ∧ x=3*a-3 ∧ (y=3*a-2 ∨ y=3*a) ∧ (t=28 ∧ y=3*a-2 ∨ t=22 ∧ y=3*a) ∨
      n=19 ∧ x=3*a-3 ∧ y=3*a-2 ∧ t=16 ∨ n=22 ∧ x=3*a-2 ∧ y=3*a-1 ∧ t=16 ∨
      n=28 ∧ x=3*a-1 ∧ y=3*a ∧ t=16) :
    Line a c t (duo a c P x y) := by
  have :=s.width;have :=s.offset
  refine h.trim s (by omega) (by omega) (by omega) ?_ (by omega) (by omega) ?_
  · intro z _ u;rcases g with ⟨rfl,rfl,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> unfold tag <;> simp <;> omega
  rw [pop0]
  intro z l u p
  have :=h.top _ p.1.1
  have d:=p.1.2;unfold D at d;omega

end Line

end
end NearPass.Fans
