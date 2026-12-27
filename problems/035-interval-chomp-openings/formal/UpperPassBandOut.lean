import UpperPassBand
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem Band.back (s : Band a c k m P) (f : Pass a c) (w : ¬P (2*a-1))
    (b : Bcount a P%2=0) (l : 1≤i) (r : i≤3) :
    Lose a c (duo a c P a (2*a+1-c+i)) := by
  have := s.s.arith
  rw [show 2*a+1-c+i=a+(k+4+i) by omega]
  refine toFour f s.toBase w s.toBase.whole (by omega) (by omega) ?_
    (.inr (by intro t h; have := s.roof h; omega)) b (.inl ?_)
  · rw [←show 2*a+1-c+i=a+(k+4+i) by omega]; exact s.trio _ l r
  intro j z u e
  rw [Hcut s.s (by omega) (by omega) u,Hcut s.s (by omega) (by omega) (by omega),
    and_iff_left (by omega : a+(k+4+i)≠2*a+1-c+j),
    and_iff_left (by omega : a+(k+4+i)≠2*a+1-c+(j+1))]
  exact s.pairs j z u e

theorem Band.earlyB (s : Band a c k m P) (f : Pass a c) (ok : ¬burden a k P)
    (v : j<k) : Win a c (cut a c P (a+j)) := by
  have := s.s.arith
  have d : ¬alarm a k P := fun q => ok (.inl q)
  by_cases z : j=0
  · subst j
    by_cases w : P (2*a-1)
    · exact zeroB f s.toBase w
    have b : Bcount a P%2≠1 := fun h => ok (.inr (.inl ⟨w,h⟩))
    exact .pick ⟨s.trio 1 (by omega) (by omega),by unfold D; omega⟩
      (s.back f w (by omega) (by omega) (by omega))
  by_cases early : P (a+k) ∧ Range k m j
  · have p := s.pre j v
    have := Bdrop (a:=a) (c:=c) (by omega) (by omega) p
    refine Shield.alt f (s.hole early.1 early.2) ⟨?_,?_⟩ ?_
    · intro i l r e
      rw [Hcut s.s (by omega) (by omega) r,Hcut s.s (by omega) (by omega) (by omega),
        and_iff_left (by omega : a+j≠2*a+1-c+i),
        and_iff_left (by omega : a+j≠2*a+1-c+(i+1))]
      exact s.pairs i l r e
    · exact fun _ _ => ⟨s.trio 1 (by omega) (by omega),by unfold D; omega⟩
    rw [cut,and_iff_left (show ¬D a c (a+j) (2*a-1) by unfold D; omega)]
    constructor
    · intro w
      have b : Bcount a P%2≠0 := fun h => ok (.inr (.inr ⟨w,early.1,s.together d early.1,h⟩))
      omega
    intro h
    exact Classical.byContradiction fun w => ok (.inr (.inl ⟨w,by omega⟩))
  exact s.smallB f (by omega) v d early

theorem Band.mirror (s : Band a c k m P) (w : ¬P (2*a-1)) (v : Code a k m P z)
    (l : 4≤i) (r : i<c-2) (p : H a c P i) :
    ∃ y, cut a c P (2*a+1-c+i) y ∧ Band a c k m (duo a c P (2*a+1-c+i) y)
      ∧ Code a k m (duo a c P (2*a+1-c+i) y) z := by
  have := s.s.arith
  obtain ⟨j,u,t,q,n,_,g⟩ := pairedStep s.s s.pairs l r p
  let x := 2*a+1-c+i
  let y := 2*a+1-c+j
  have h : a+k+8≤x ∧ x<2*a-1 ∧ a+k+8≤y ∧ y<2*a-1 ∧ x≠y := by unfold x y; omega
  let Q := duo a c P x y
  have b : ∀ d, 1≤d → d<c-2 → (H a c Q d ↔ remove (remove (H a c P) i) j d) := by
    intro d m e
    unfold H Q remove x y
    rw [duo_eq]
    unfold Gone D
    constructor
    · rintro ⟨p,n⟩; exact ⟨⟨p,by omega⟩,by omega⟩
    rintro ⟨⟨p,d⟩,u⟩; exact ⟨p,by omega⟩
  have eq (t u) (sl : slot a k m t u) : Q u ↔ P u := by
    unfold Q
    rw [duo_eq]
    constructor
    · exact And.left
    intro p'
    have := cutC s.s s.legal (e:=a-1) (by rw [show a+(a-1)=2*a-1 by omega]; exact w) (by omega) p'
    refine ⟨p',?_⟩
    unfold Gone D
    unfold slot left right at sl
    omega
  obtain ⟨o,d,a',m'⟩ := s.gap
  have hq : Band a c k m Q := by
    refine ⟨(s.toEdge.take (x:=x) (by omega) (.inl (by omega))).take (by omega) (.inl (by omega)),
      ⟨o,d,a',fun p => m' p.1.1⟩,?_,?_,fun h => False.elim (w h.1.1)⟩
    · intro t u v
      exact (b t u (by omega)).mpr ⟨⟨s.trio t u v,by omega⟩,by omega⟩
    intro t d e o
    rw [b t (by omega) e,b _ (by omega) (by omega)]
    exact g t d e o
  exact ⟨y,⟨q,by change ¬D a c x y; unfold D; omega⟩,hq,v.pair (Q:=Q) (fun j _ t => eq j t)
    (by rw [popEq (Q:=P) (fun t l r => eq 15 t (slotMid.mpr ⟨l,r⟩))])⟩

end
end UpperPass
