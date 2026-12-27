import ArchSpanShelfE
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Shelf.topY (s : Data a c k n) (h : Shelf a c k i P)
    (out : Outer a k i P) (l : lo a k+a<x) (d : x<hi a+a) (p : P x)
    (top : P (lo a k+3*a-2)) : Answer a c P x (hi a+a) := by
  have :=s.ranges
  obtain ⟨t,f⟩:=out.2 top
  have q:P (hi a+a):=f _ (Nat.le_refl _) (by unfold endY;omega)
  have g:cut a c P x (hi a+a):=⟨q,by unfold D;omega⟩
  refine ⟨p,g,?_⟩
  have bd:=h.cleared s (x:=x) (y:=hi a+a) (by
    intro j l p;have :=out.1 _ l p;have b:=h.bound j p;unfold endZ at b;unfold Gone D;omega)
  have small(j) (r:lo a k≤j) (m:j<hi a) :
      duo a c P x (hi a+a) (j+a) ↔ j+a≠x:=by
    rw [duo_eq,and_iff_right (h.fullW _ (by omega) (by omega))];unfold Gone D;omega
  have w₀:= (h.stats s).2.2.2.1
  have :=(highStroke s (by omega) d p).2.2.2.2
  have :=(past (P:=cut a c P x) s (Nat.le_refl _)).2.2.2.2
  apply Crown.loss s
  refine ⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,by unfold duo;omega,
    h.align s l (by omega),?_⟩
  · intro j l d;rw [below2 (by omega) (by omega),h.lower _ l d];omega
  · intro j l;by_cases b:j<endY a k
    · rw [duo_eq,and_iff_right (f _ l b)]
      unfold endY at b ⊢;unfold Gone D;omega
    exact iff_of_false (fun p=>b (bd j p)) (fun t=>b t.2)
  by_cases b:hi a-1+a=x
  · right
    refine ⟨lo a k,Nat.le_refl _,by omega,by omega,?_⟩
    intro j l d;rw [small _ l d];omega
  exact .inl ((small _ (by omega) (by omega)).mpr b)

theorem Shelf.tailY (s : Data a c k n) (h : Shelf a c k i P)
    (out : Outer a k i P) (l : lo a k+a<x) (d : x<hi a+a) (p : P x)
    (top : ¬P (lo a k+3*a-2)) : ¬goodAt a c off P x := by
  have :=s.ranges
  have e:hi a+a<endY a k:=by unfold endY;omega
  obtain ⟨y,b,q,z⟩:∃ y,hi a+a-2≤y ∧ y<hi a+a ∧ (y+1=hi a+a ∨ x+1=hi a+a) ∧ x≠y:=by
    by_cases u:x+1=hi a+a
    · exact ⟨hi a+a-2,by omega,by omega,.inr u,by omega⟩
    exact ⟨hi a+a-1,by omega,by omega,.inl (by omega),by omega⟩
  apply (h.yy s (by omega) (by omega) p (by omega) (by omega) (h.fullW y (by omega) q)
    z.2 _ (.inr ⟨iff_of_true d q,l,by omega⟩)).reject
  intro j l g
  have :=out.1 j l g
  have m:=h.bound _ g;unfold endZ at m
  have b:j≠lo a k+3*a-2:=fun e=>top (e ▸ g)
  have :=z.1;unfold Gone D;omega

theorem Shelf.loss (s : Data a c k n) (h : Shelf a c k i P) : Loss a c off P := by
  have :=s.ranges
  apply Span.defend (F:=Shelf a c k i) (b:=endZ a k) (fun _ f=>f.bound) _ h
  intro Q f ih x p
  by_cases l:x<lo a k
  · have e:¬key a k Q:=by
      obtain ⟨_,_,_,w₀,t⟩:=f.stats s
      rintro ⟨_,(⟨q,_⟩|⟨_,q,_⟩)⟩
      · exact q t
      omega
    exact quiet s f.toRoom e l
  by_cases r:x≤hi a
  · exact f.onV s (by omega) r p
  by_cases g:x<lo a k+a
  · exact f.onU s (by omega) g p
  by_cases e:lo a k+2*a≤x
  · exact f.zPair s e p ih
  have d:x<endY a k:=by
    have u:x≠endY a k:=fun w=>f.noY (w ▸ p)
    unfold endY at *;omega
  rcases f.sides with b|b
  · exact f.near s b (by omega) d p
  by_cases j:hi a+a≤x
  · exact f.beyond s b j d p
  by_cases q:x=lo a k+a
  · subst x;exact (f.first s b).reject
  by_cases z:Q (lo a k+3*a-2)
  · exact (f.topY s b (by omega) (by omega) p z).reject
  exact f.tailY s b (by omega) (by omega) p z
#print axioms Shelf.loss
end Span
end
end Current.Wide.Arch

