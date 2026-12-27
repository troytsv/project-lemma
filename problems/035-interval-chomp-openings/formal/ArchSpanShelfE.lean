import ArchSpanShelfY
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Shelf.near (s : Data a c k n) (h : Shelf a c k i P)
    (inn : Inner a k P) (l : lo a k+a≤x) (d : x<endY a k) (p : P x) :
    ¬goodAt a c off P x := by
  have :=s.ranges
  have b:hi a+a<endY a k:=by unfold endY;omega
  by_cases g:x<hi a+a
  · obtain ⟨y,u,v,e⟩:∃ y,lo a k+a≤y ∧ y<hi a+a ∧
        ((x=lo a k+a ∧ y=lo a k+a+1) ∨ (x≠lo a k+a ∧ y=lo a k+a)):=by
      by_cases t:x=lo a k+a
      · exact ⟨lo a k+a+1,by omega,by omega,.inl ⟨t,rfl⟩⟩
      exact ⟨_,Nat.le_refl _,by omega,.inr ⟨t,rfl⟩⟩
    apply (h.yy s l d p u (by omega) (h.fullW _ u v) (by omega) _ (.inl ⟨inn,.inl ⟨g,v⟩⟩)).reject
    intro z r f;have :=inn.2.1 z r f;unfold Gone D;omega
  have z:=h.fullW (lo a k+a+1) (by omega) (by omega)
  apply (h.yy s l d p (by omega) (by omega) z (by omega) _ (.inl ⟨inn,.inr ⟨by omega,by omega⟩⟩)).reject
  intro j r f
  have u:j≠lo a k+2*a:=fun e=>inn.2.2 (e ▸ f) x (by omega) d p
  have :=inn.2.1 j r f
  unfold Gone D;omega

theorem Shelf.beyond (s : Data a c k n) (h : Shelf a c k i P)
    (out : Outer a k i P) (l : hi a+a≤x) (d : x<endY a k) (p : P x) :
    ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨v,b,m,z⟩:=popOther l d p h.balance
  obtain ⟨y,g,t,q,e,u⟩:∃ y,hi a+a≤y ∧ y<endY a k ∧ P y ∧ x≠y ∧
      (P (hi a+a) → x=hi a+a ∨ y=hi a+a):=by
    by_cases w:P (hi a+a) ∧ x≠hi a+a
    · exact ⟨_,Nat.le_refl _,by omega,w.1,w.2,fun _=>.inr rfl⟩
    exact ⟨_,b,m,z.1,z.2.symm,fun v=>.inl (Classical.byContradiction fun e=>w ⟨v,e⟩)⟩
  apply (h.yy s (by omega) d p (by omega) t q e _ (.inr ⟨by omega,by omega,by omega⟩)).reject
  intro j r f
  obtain ⟨w,p₀⟩:=out.1 _ r f
  have :=u p₀
  have end₀:=h.bound _ f
  unfold endZ at end₀
  unfold Gone D;omega

theorem Shelf.first (s : Data a c k n) (h : Shelf a c k i P)
    (out : Outer a k i P) : Answer a c P (lo a k+a) (hi a) := by
  have :=s.ranges
  have v₁:=h.fullW _ (Nat.le_refl _) (by omega)
  obtain ⟨_,v₂,m,b,u⟩:=h.stats s
  have q:cut a c P (lo a k+a) (hi a):=⟨u,by unfold D;omega⟩
  refine ⟨v₁,q,?_⟩
  have bd:Bare a c k (cut a c (cut a c P (lo a k+a)) (hi a)):=by
    refine ⟨shared2 s h.toRoom (by omega) (by omega),?_⟩
    intro i p
    have e:=p.2;unfold D at e
    by_cases j:lo a k+2*a≤i
    · have :=out.1 i j p.1.1;omega
    have t:i≠lo a k+2*a-1:=fun e=>h.noY (show P (lo a k+2*a-1) from e ▸ p.1.1)
    omega
  obtain ⟨_,v₃,_,m₁,b₁⟩:=highStroke s (Nat.le_refl _) (by omega) v₁
  have v₄:=(takeV s.toSize (by omega :lo a k≤hi a) (Nat.le_refl _) q).2.2.2
  rw [ite_eq_left rfl] at v₄
  have :=(lowerStroke s (by omega) (Nat.le_refl _) q).2
  have :=topV (k:=k) s.toSize q
  have t:First a k (cut a c P (lo a k+a)) (lo a k+1):=by
    refine ⟨by omega,by omega,⟨h.fullW _ (by omega) (by omega),by unfold D;omega⟩,?_⟩
    intro i l d p;exact p.2 (.inl (by omega))
  exact (law s bd).mpr (.inr ⟨by omega,.inr ⟨fun p=>p.2 (.inl rfl),
    by omega,lo a k+1,t.remains s.toSize (by omega) (Nat.le_refl _) q,by omega⟩⟩)
#print axioms Shelf.first
#print axioms Shelf.beyond
#print axioms Shelf.near
end Span
end
end Current.Wide.Arch

