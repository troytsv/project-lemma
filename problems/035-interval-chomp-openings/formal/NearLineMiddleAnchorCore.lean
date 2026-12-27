import NearLineMiddleAnchorOdd
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Core (a c x r t : Nat) (P : Board) extends Plain a c x r P where
  pos : 2≤r
  strict : x<t
  high : t≤c-2
  last : P (2*a-1)
  first : U a P t%2=0
  final : H a c P t=1
  guard : 2≤H a c P x

theorem Core.front (s : Size a c) (h : Core a c x r t P) (w : i<r) : P (a+i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.le; have := h.top
  exact Hall.forced s h.toFrame ((h.row (2*a+i) (by omega)).mpr (by omega))
    (by omega) (by omega) (by omega) (by omega)

theorem Core.free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : Core a c x r t P) : Hall.AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.le; have := h.top; have := h.pos; have := h.evenR
  have v := h.front (i:=0) s (by omega)
  apply Hall.classify s ll hl h.toFrame _ (fun _ _ => noHigh v)
  rintro i d ⟨_,_,⟨_,b,_,m,o⟩|⟨_,o,w,_⟩⟩
  · exact m.2 0 (by omega) v
  by_cases e : i≤x
  · have j := h.guard
    unfold H at j w
    rw [Gap.add _ (j:=a+k a c+x) (by omega) (by omega)] at w; omega
  unfold T at o
  rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
    popfull (fun z l r => (h.row z l).mpr r),
    pop0 (fun z l r p => by have := (h.row _ (by omega)).mp p; omega)] at o
  omega

theorem Core.hit (s : Size a c) (ll : LowLaw a c) (h : Core a c x r t P)
    (l : 0<i) (v : i<r) (o : i%2=1) : won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.le; have := h.top; have := h.strict; have := h.high; have := h.first
  have u : U a (cut a c P (a+i)) t + 1 = U a P t :=
    dPop (by omega) (by omega) (by omega) (h.front s v)
  have w : H a c (cut a c P (a+i)) t = H a c P t := cPop (by omega) (by omega)
  rw [h.final] at w
  have n : T a (cut a c P (a+i)) t=i := by
    unfold T
    rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
      popfull (fun z l d => survives ((h.row z l).mpr (by omega)) (by omega) (by omega)),
      pop0 (fun z l d p => by have := p.2; unfold D at this; omega)]
    omega
  intro v'
  exact (recursion.mp v').2 ⟨_,(ll _ (h.toFrame.keep (by omega)) t (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨survives ((h.row _ (by omega)).mpr (by omega))
      (by omega) (by omega),by omega,w,survives h.last (by omega) (by omega)⟩⟩⟩

theorem Core.startMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (h : Core a c x r t P) : won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.pos; have := h.top; have := h.le; have := h.evenB
  have v := h.front (i:=0) s (by omega)
  have n : above a (cut a c P a)+1=above a P := dPop (by omega) (by omega) (by omega) v
  apply Hall.oddPure s ll hl (h.toFrame.keep (by omega)) (by omega)
  intro z p
  have := h.toPlain.max s _ p.1; have := p.2; unfold D at this; omega

theorem Core.odd (s : Size a c) (h : Core a c x r t P) (l : x<i) (v : i≤c-2)
    (u : U a (cut a c P (2*a-1)) i%2=0) (e : H a c (cut a c P (2*a-1)) i%2=1) :
    OddEnd a c (r-1) i (duo a c P (2*a-1) (2*a+(r-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.pos; have := h.top; have := h.le; have := h.evenB; have := h.evenR
  have front : ∀ z, a≤z → z<a+r → duo a c P (2*a-1) (2*a+(r-1)) z := by
    intro z j w; obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le j
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (h.front s (by omega))
  have C : ∀ z, 2*a≤z → z<2*a+(r-1) → duo a c P (2*a-1) (2*a+(r-1)) z :=
    fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      ((h.row z j).mpr (by omega))
  have n : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) h.last
  have n' : above a (duo a c P (2*a-1) (2*a+(r-1)))=above a (cut a c P (2*a-1)) :=
    cPop (by omega) (by omega)
  refine ⟨duoFrame h.toFrame (by omega) (by omega),by omega,by omega,by omega,v,by omega,
    fun d => d.1.2 (.inl rfl),front _ (by omega) (by omega),front _ (by omega) (by omega),
    C _ (by omega) (by omega),?_,?_,?_,?_,?_,.inl (by omega)⟩
  · unfold U duo; rw [cPop (by omega) (by omega)]; exact u
  · unfold H duo; rw [cPop (by omega) (by omega)]; exact e
  · intro z b w o
    exact iff_of_true (front _ (by omega) (by omega)) (front _ (by omega) (by omega))
  · intro z b w o
    exact iff_of_true (C _ (by omega) (by omega)) (C _ (by omega) (by omega))
  intro z p
  by_cases v : z<2*a
  · omega
  have := (h.row _ (by omega)).mp p.1.1
  have := p.2; unfold D at this; omega

end
end NearPass.Anchor
