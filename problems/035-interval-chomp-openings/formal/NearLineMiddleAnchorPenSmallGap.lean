import NearLineMiddleAnchorPenSmallShort
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Small.edgeLoss (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Small a c l m y P) (r : c-2≤y)
    (p : P (a+(c-3))) : won a c (cut a c P (a+(c-3))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  have q := (f.row (2*a+(l+1)) (by omega)).mpr (by omega)
  apply done (survives q (by omega) (by omega))
  let Q := duo a c P (a+(c-3)) (2*a+(l+1))
  change Loss a c off Q
  have same : ∀ z, a≤z → z<2*a → z≠a+m → z≠a+y → z≠2*a-2 → z≠a+(c-3) → Q z :=
    fun z l u b g t d => (duoSame (by omega) (by omega) d (by omega)).mpr (f.yes l u b g t)
  have cc : ∀ z, 2*a≤z → (Q z ↔ z<2*a+m ∧ z≠2*a+l ∧ z≠2*a+(l+1)) := by
    intro z b; unfold Q;rw [duoEq,f.row _ b];unfold D; omega
  have e : above a Q+1=above a P := popDrop (by omega) (by omega) p
    (fun z j u => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have u : U a Q (c-2)+1=U a P (c-2) := popDrop (by omega) (by omega) p
    (fun z j u => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have w : T a Q a+1=T a P a := popDrop (by omega) (by omega) q (by
    intro z j u;unfold Q;rw [duoEq,f.row _ j]; unfold D;omega)
  have := f.evenB s; have := f.evenC s; have pr := f.prefixB s (i:=c-2) (by omega)
  rw [ite_eq_left (by omega : m<c-2),ite_eq_right (by omega : ¬y<c-2)] at pr
  apply gapGood s ll hl hh (r:=l)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),fun z p => by have := f.bnd s p.1.1; omega,
    f.lo,by omega,fun i b => (cc _ (by omega)).mpr (by omega),
      fun p => by have := (cc _ (by omega)).mp p; omega⟩,f.odd,by omega,by omega,by omega,
    same _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    same _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun p => p.1.2 (.inl rfl),?_⟩
  intro i b j p n
  by_cases t : l<i
  · exact False.elim (n l (by omega) t (same _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
  omega

theorem Small.three (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Small a c l m y P) (r : m=3) :
    Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.lo; have := f.hi; have := f.odd; have := f.width; have := f.le; have := f.max; have := f.mode
  have p : Twin a c 2 P := ⟨f.toFrame,
    f.yes (by omega) (by omega) (by omega) (by omega) (by omega),
    f.yes (by omega) (by omega) (by omega) (by omega) (by omega),
    (f.row _ (by omega)).mpr (by omega),(f.row _ (by omega)).mpr (by omega),
    fun z q l => by have := (f.row _ l).mp q;omega⟩
  have b := f.yes (i:=a+2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have j := f.yes (i:=a+(c-3)) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t : ∀ z, a+k a c+(c-3)≤z → z<2*a-1 → ¬P z :=
    fun z l r q => by have := (f.cols _ (by omega) (by omega)).mp q; omega
  by_cases e : H a c P 2%2=0
  · obtain ⟨x,h,b',d,g⟩ := swing s (f.last s) (by omega) (by omega) j t
    exact sl.two p (f.evenB s) b (f.last s) e h b' d g
  have n := f.count s
  have : k a c+2≤y := by split at n <;> omega
  split at n <;> try omega
  have g := f.prefixB s (i:=c-3) (by omega)
  rw [ite_eq_left (by omega : m<c-3),ite_eq_right (by omega : ¬y<c-3)] at g
  exact pen s ll hl hh sl ⟨p,f.evenB s,b,j,f.last s,by omega,
    singleton s (by omega) (f.last s) t,by omega,
    f.yes (by omega) (by omega) (by omega) (by omega) (by omega),by omega⟩


end
end NearPass.Anchor.Pen
