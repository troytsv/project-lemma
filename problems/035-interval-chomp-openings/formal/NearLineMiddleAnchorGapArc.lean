import NearLineMiddleAnchorGapCenter
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem arc (b : l≤i) (u : i≤r) (e : r%2=l%2) (d : pairs P l r)
    (p : pop P l i%2=1) : l<i ∧ i<r ∧ i%2≠l%2 ∧ P (i-1) ∧ P i := by
  have n : i%2≠l%2 := by
    intro g;have := (d.sub (j:=i) (Nat.le_refl _) u rfl).even g; omega
  have m := d (i-1) (by omega) (by omega) (by omega)
  rw [show i-1+1=i by omega] at m
  have h : P (i-1) := by
    apply Classical.byContradiction; intro g
    have := (d.sub (j:=i-1) (Nat.le_refl _) (by omega) rfl).even (by omega)
    rw [show i=i-1+1 by omega,pop,ite_eq_left (show l≤i-1 by omega),bit0 g] at p
    omega
  exact ⟨by omega,by omega,n,h,m.mp h⟩

theorem fork (d : Domino P l r) (v : r%2≠l%2) (b : l≤i) (u : i≤r)
    (p : pop P l i%2=1) : l<i ∧ i<r ∧ P (i-1) ∧ P i := by
  obtain ⟨x,y,z,t,a,g,h⟩ := d
  by_cases j : i≤x
  · obtain ⟨m,q,_,b,d⟩:=arc b j t a p
    exact ⟨m,by omega,b,d⟩
  rw [Gap.add _ (j:=x+1) (by omega) (by omega),pop,ite_eq_left y,bit0 g] at p
  have := a.even t
  obtain ⟨m,q,_,b,d⟩:=arc (i:=i) (by omega) u (by omega) h (by omega)
  exact ⟨by omega,q,b,d⟩

theorem splitDomino (s : Size a c) (o : b%2=1) (_u : b<c-3) (q : P (2*a))
    (d : Domino P (2*a+1) (2*a+k a c))
    (l : ¬P (2*a+b)) (r : ¬P (2*a+(b+1)))
    (m : ¬P (2*a+w) ∨ ¬P (2*a+(w-1)))
    (g : pairs P (2*a+1) (2*a+b))
    (j : 0<i) (v : i≤k a c) (e : T a P i%2=0) : i<k a c ∧ CutOK a b w P i := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold T at e;rw [firstBit q (by omega)] at e
  obtain ⟨h,t,y,z⟩ := fork (i:=2*a+i) d (by omega) (by omega) (by omega) (by omega)
  rw [show 2*a+i-1=2*a+(i-1) by omega] at y
  have n : i≠w := by rintro rfl;exact m.elim (fun n=>n z) (fun n=>n y)
  refine ⟨by omega,by omega,y,z,n,?_⟩
  by_cases a' : i≤b
  · obtain ⟨_,_,n,_⟩ := arc (i:=2*a+i) (by omega) (by omega) (by omega) g (by omega)
    exact .inl ⟨by exact Nat.lt_of_le_of_ne a' (fun x=>l (x ▸ z)),by omega⟩
  exact .inr (Nat.lt_of_le_of_ne (by omega) (fun e=>r (e.symm ▸ z)))
end
end NearPass.Anchor.Gap
