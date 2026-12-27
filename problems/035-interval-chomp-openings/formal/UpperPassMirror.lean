import UpperPassHole
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

abbrev Bound (a c k m e : Nat) (P : Board) :=
  Shield a c k m e P ∧ ¬P (2*a-1) ∧ Bcount a P%2=0 ∧ Cap c (H a c P)

theorem Base.safe (s : Base a c k m P) : ¬fan a P := by
  have := s.s.arith
  rintro ⟨_,h|⟨_,h,_⟩⟩
  · exact h (s.allA _ (by omega))
  exact h (s.allB 0 (by omega))

theorem Base.take (s : Base a c k m P) (l : a+k<x) (v : x<2*a ∨ 3*a≤x) :
    Base a c k m (cut a c P x) := by
  have := s.s.arith
  exact ⟨s.s,s.legal.cutAt (by omega),fun t h => ⟨s.allA t h,by unfold D; omega⟩,
    ⟨s.tail,by unfold D; omega⟩,fun t h => ⟨s.allB t h,by unfold D; omega⟩,
    fun t h => ⟨s.allC t h,by unfold D; omega⟩⟩

theorem Shield.take (p : Shield a c k m e P) (l : a+k<x) (v : x<2*a ∨ 3*a≤x) :
    Shield a c k m e (cut a c P x) := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  refine ⟨p.toBase.take l v,p.zone,?_,fun t h => ⟨p.wide t h,by unfold D; omega⟩⟩
  intro t u; rw [cut,and_iff_left (show ¬D a c x (a+t) by unfold D; omega),p.pre _ u]

theorem Bdrop (h : a≤x) (b : x<2*a-1) (p : P x) :
    Bcount a (cut a c P x)+1=Bcount a P := dPop (by omega) h b p

theorem Bsame (h : 2*a-1≤x) : Bcount a (cut a c P x)=Bcount a P :=
  cPop (by omega) (by omega)

theorem Hcut (s : Frame a c k m) (l : a≤x) (_r : 1≤i) (v : i<c-2) :
    H a c (cut a c P x) i ↔ H a c P i ∧ x≠2*a+1-c+i := by
  have := s.arith
  unfold H cut; apply and_congr_right; intro _; unfold D; omega

theorem Cap.central (s : Frame a c k m) (l : a≤x) (u : x≤a+k+4 ∨ 2*a-1≤x)
    (h : Cap c (H a c P)) : Cap c (H a c (cut a c P x)) := by
  have := s.arith
  apply capEq s _ h
  intro i r v; rw [Hcut s l r v,and_iff_left (by omega : x≠2*a+1-c+i)]

theorem capCut (s : Frame a c k m) (v : 1≤i) (h : Cap c (remove (H a c P) i)) :
    Cap c (H a c (cut a c P (2*a+1-c+i))) := by
  have := s.arith
  apply capEq s _ h
  intro j l r
  rw [Hcut s (by omega) l r]
  unfold remove; apply and_congr_right; intro _; omega

theorem afterB (s : Frame a c k m) (h : Cap c (H a c P)) (p : P x)
    (l : a+k<x) (r : x<2*a-1) :
    Choice c (H a c (cut a c P x)) := by
  have := s.arith
  by_cases b : x≤a+k+4
  · exact capChoice (Cap.central s (by omega) (.inl b) h)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
  have eq : ∀ j, 1≤j → j<c-2 → (H a c (cut a c P (2*a+1-c+i)) j ↔ remove (H a c P) i j) := by
    intro j u v
    rw [Hcut s (by omega) u v]; unfold remove; apply and_congr_right; intro _; omega
  rcases afterCap s h (i:=i) (by omega) (by omega) p with g|⟨v,d,w,t,f⟩
  · left
    have := s.arith
    rcases g with g|⟨g,z⟩|⟨r,z,l,u,v,t,p,q,b,g⟩
    · exact .inl (fun i l r e => by rw [eq i (by omega) r,eq _ (by omega) (by omega),g i l r e])
    · refine .inr (.inl ⟨?_,mt (eq _ (by omega) (by omega)).mp z⟩)
      intro i l r e
      rw [eq i l (by omega),eq _ (by omega) (by omega),g i l r e]
    refine .inr (.inr ⟨r,z,l,u,v,t,(eq _ (by omega) (by omega)).mpr p,(eq _ (by omega) v).mpr q,
      fun i d e => mt (eq i (by omega) e).mp (b i d e),?_⟩)
    intro i l r e
    dsimp only
    rw [eq i (by omega) r,eq _ (by omega) (by omega)]
    exact g i l r e
  refine .inr ⟨v,d,w,(eq v d w).mpr t,capEq s ?_ f⟩
  intro j u v
  exact and_congr (eq _ u v) Iff.rfl

end
end UpperPass
