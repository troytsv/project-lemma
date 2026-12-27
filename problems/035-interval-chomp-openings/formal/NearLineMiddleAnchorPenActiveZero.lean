import NearLineMiddleAnchorPenOrigin
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Active.lastGap (s : Size a c) (tl : TwoRowsLaw a c) (f : Active a c l i P)
    (l' : l=1) (w : i=a-4) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.left;have := f.right;have := f.parity
  let Q := duo a c P (2*a) (2*a+(c-4))
  have p := (f.front (c-4) (by omega)).mpr (by omega)
  apply done (survives p (by omega) (by omega))
  obtain ⟨g,b,m⟩ := (f.shell s).origin s (x:=c-4) (by omega) (by omega) (by omega)
    (fun z p v => by have := f.bound _ p v; omega)
  apply (tl g).mpr
  have high : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ z<3*a-4) := by
    intro z b u;unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    rw [f.tail j (by omega) (by omega)];omega
  have full : ∀ t,t<c-5 → V a c Q t=3*a-4-(2*a+k a c+t) := by
    intro t b;unfold V
    rw [Gap.add _ (j:=3*a-4) (by omega) (by omega),popfull (r:=3*a-4)
      (fun z j u => (high _ (by omega) (by omega)).mpr u),
      pop0 (l:=3*a-4) (fun z j u q => by have := (high _ (by omega) u).mp q;omega),Nat.add_zero]
  refine .inl ⟨b,m,fun j g o => ⟨?_,?_⟩⟩
  · intro t v e n h
    change V a c Q t%2=1 at h
    obtain ⟨x,w,d⟩ := vPoint s (show V a c Q t≠0 by omega)
    have := w.1;have := (high _ (by omega) (by omega)).mp w.2
    rw [full t (by omega)] at h
    have g : T a Q t=2*a+t-(2*a+2) := by
      unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
        pop0 (r:=2*a+2) (by
          intro z j u q;have := ((f.shell s).atC j (by omega)).mp q.1.1
          have := q.1.2;unfold D at this;omega),Nat.zero_add]
      apply popfull
      intro z j u
      exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (((f.shell s).atC (by omega) (by omega)).mpr (by omega))
    change T a Q t%2=1 at n;omega
  intro h
  have e : F a c Q=1 := h.2.1
  have r := full 0 (by omega);unfold V at r;rw [Nat.add_zero] at r;unfold F at e;omega

theorem Active.firstGap (s : Size a c) (tl : TwoRowsLaw a c) (f : Active a c l i P)
    (l' : l=1) (w : i<a-4) : won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.hi; have := f.odd
  have := f.left;have := f.right;have := f.parity
  let Q := duo a c P (2*a) (a+(c-5))
  have d := f.shell s
  have p := d.get (z:=a+(c-5)) (by omega) (by omega) (by omega)
  apply done (survives p (by omega) (by omega))
  have g : Rows a c Q := ⟨duoFrame f.toFrame (by omega) (by omega),
    fun z p => by have := d.bound _ p.1.1;have := p.2;unfold D at this;omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (d.get (by omega) (by omega) (by omega)),
    fun p => p.1.2 (.inl rfl)⟩
  have near : ∀ z, 2*a≤z → z<2*a+k a c → (Q z ↔ 2*a+2≤z ∧ z<2*a+(c-5)) := by
    intro z h u;unfold Q;rw [duoEq];unfold D
    constructor
    · rintro ⟨q,m⟩
      have v : z≠2*a+l := by intro e;exact ((f.front l f.hi).mp (e ▸ q)) rfl
      omega
    intro r;exact ⟨(d.atC h (by omega)).mpr (by omega),by omega⟩
  have far : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ z=3*a-4) := by
    intro z b v
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤z)
    unfold Q;rw [duoEq,f.tail _ (by omega) (by omega)];unfold D;omega
  have o : above a Q+1=above a P := popDrop (by omega) (by omega) p
    (fun z l u => (duoBefore (by omega) (by omega)).trans (and_congr_right (fun _ => and_iff_right (by omega))))
  have := d.eb s
  have n : L a c Q%2=1 := by
    unfold L
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),
      pop0 (r:=2*a+2) (by intro z j u q;have := (near z j (by omega)).mp q;omega),
      Gap.add _ (l:=2*a+2) (j:=2*a+(c-5)) (by omega) (by omega),
      popfull (l:=2*a+2) (by intro z j u;exact (near _ (by omega) (by omega)).mpr (by omega)),
      pop0 (l:=2*a+(c-5)) (by intro z j u q;have := (near z (by omega) u).mp q;omega)]
    omega
  have one : F a c Q=1 := popSingle (x:=3*a-4) (by omega) (by omega)
    ((far _ (by omega) (by omega)).mpr rfl) (fun z b v => (far z b v).mp)
  have same : ∀ j, Right a c Q j → j=c-5 := by
    intro j h; have := h.1;have := (far _ (by omega) (by omega)).mp h.2;omega
  apply (tl g).mpr
  refine .inr ⟨by omega,n,by omega,?_,2,⟨⟨by omega,(near _ (by omega) (by omega)).mpr (by omega)⟩,
    fun i h => by have := h.1;have := (near _ (by omega) (by omega)).mp h.2;omega⟩,rfl,
    fun i h => .inl (by have := same i h;omega)⟩
  intro j b v e u
  by_cases h : j≤c-5
  · rw [vAll s (fun x q => by have := same x q;omega)] at u;omega
  rw [tAll v (fun i g => by have := g.1;have := (near _ (by omega) (by omega)).mp g.2;omega)] at e
  omega

end
end NearPass.Anchor.Pen
