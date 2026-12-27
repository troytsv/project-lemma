import NearLineMiddleSwitchTrim
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
structure Harness (a c b : Nat) (P : Board) extends Frame a c P where
  zero : P a
  lim : 1≤b ∧ b≤c-3 ∧ b%2=1
  bp : pairs P (a+1) (a+b)
  hold : P (a+b) ∧ P (a+(b+1))
  u : U a P (c-3)%2=1
  high : Stock a c P
  origin : P (2*a)
  cp : pairs P (2*a+1) (2*a+(c-3))
  gap : ∀ i, c-3≤i → i<k a c → ¬P (2*a+i)
  strict : ∀ i j, i<c-3 → P (2*a+i) → j<c-1 → P (2*a+k a c+j) → i<j
  roof : ∀ z, P z → z<3*a+(c-3)

theorem Harness.low (s : Size a c) (h : Harness a c b P) : U a P (c-2)%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o := h.u; unfold U at *
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
    popfull (l:=a+(c-3)) (fun z l r => by rw [show z=a+(c-3) by omega]; exact h.high.edge s)]
  omega

theorem Harness.total (s : Size a c) (h : Harness a c b P) : above a P%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have o := h.u; unfold U at o; unfold above
  rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)]
  have := h.high.even s
  omega

theorem Harness.small (s : Size a c) (h : Harness a c b P) : T a P (c-3)%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  exact oddFrom h.origin (by omega) h.cp (by omega)

theorem Harness.zeroMove (s : Size a c) (ll : LowLaw a c) (h : Harness a c b P) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have lim:=h.lim
  obtain ⟨b,j,m,o⟩ := shiftMin s (by omega) (by omega) (by omega)
    h.bp h.hold.1
  apply oddZero (t:=b+1) s ll h.toFrame h.zero (by omega) (by omega) _ _ ⟨_,by omega,m,o⟩
  · unfold U
    rw [firstBit h.zero (by omega),Gap.add _ (j:=a+b) (by omega) (by omega)]
    rw [pop0 (l:=a+1) (r:=a+b) (by
      intro z l v p
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      exact m.2 i (by omega) (survives p (by omega) (by omega))),
      popfull (l:=a+b) (by intro z l v; rw [show z=a+b by omega]; exact m.1.1)]
    omega
  rw [h.high.count s (by omega)]
  omega

theorem Harness.pen (s : Size a c) (ll : LowLaw a c) (h : Harness a c b P) :
    won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply oneTest (t:=c-3) s ll (h.toFrame.keep (by omega))
    (survives h.origin (by omega) (by omega)) (survives (h.high.high s (by omega) (by omega))
      (by omega) (by omega)) (by omega)
  · unfold U; rw [cPop (by omega) (by omega)]; exact h.u
  · unfold T; rw [cPop (by omega) (by omega)]; exact h.small s
  have e : H a c (cut a c P (2*a-2)) (c-3)+1=H a c P (c-3) :=
    dPop (by omega) (by omega) (by omega) (h.high.high s (by omega) (by omega))
  rw [h.high.count s (by omega)] at e; omega
theorem Harness.last (s : Size a c) (ol : OriginLaw a c) (h : Harness a c b P) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨z,l,u,p,d⟩ := Gap.popmax (show pop P (2*a) (2*a+(c-3))≠0 from
    fun e => popVoid e (by omega) (by omega) h.origin)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have n : above a (cut a c P (2*a-1))+1=above a P :=
    dPop (by omega) (by omega) (by omega) (h.high.high s (by omega) (by omega))
  have := h.total s
  have max : ∀ z,cut a c P (2*a-1) z → z<3*a := by
    intro z q; have := h.roof z q.1; have := q.2; unfold D at this; omega
  apply ol.exit (m:=i+1) (h.toFrame.keep (by omega))
    (survives h.zero (by omega) (by omega)) _ (fun q => q.2 (.inl rfl))
    (survives h.origin (by omega) (by omega)) (by omega) (by omega) max
  · intro z q g
    have := max _ q
    by_cases b : z<2*a+(i+1)
    · exact .inl b
    by_cases v : z<2*a+(c-3)
    · exact False.elim (d _ (by omega) v q.1)
    by_cases e : z<2*a+k a c
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
      exact False.elim (h.gap j (by omega) (by omega) q.1)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤z by omega)
    have := h.strict i j (by omega) p (by omega) q.1
    exact .inr (by omega)
  · refine ⟨fun j => j-1,?_⟩
    intro j b v q e
    dsimp only
    have o := h.cp (2*a+(j-1)) (by omega) (by omega) (by omega)
    rw [show 2*a+(j-1)+1=2*a+j by omega] at o
    exact ⟨by omega,by omega,survives (o.mpr q.1) (by omega) (by omega),by intros; omega⟩
  · have j := h.cp.even (by omega)
    rw [Gap.add _ (j:=2*a+(i+1)) (by omega) (by omega),
      pop0 (l:=2*a+(i+1)) d] at j
    rw [cPop (by omega) (by omega)]; omega
  intro q
  have lim :=h.lim
  by_cases u : b=1
  · subst b;exact survives h.hold.2 (by omega) (by omega)
  exact survives ((h.bp _ (by omega) (by omega) rfl).mp q.1) (by omega) (by omega)

theorem Harness.cZero (s : Size a c) (hh : HallLaw a c) (h : Harness a c b P) :
    won a c (cut a c P (2*a)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have q := h.high.high (z:=a+2*(c-1)) s (by omega) (by omega)
  have n : above a (duo a c P (2*a) (a+2*(c-1)))+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := h.total s
  have b : ∀ z, duo a c P (2*a) (a+2*(c-1)) z → z<2*a+(c-3) := by
    intro z p; have := h.roof z p.1.1
    have g := p.2; have w := p.1.2; unfold D at g w
    by_cases hj : z<2*a+(c-3)
    · exact hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    exact False.elim (h.gap j (by omega) (by omega) p.1.1)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a) (a+2*(c-1)))
  refine hh.near (duoFrame h.toFrame (by omega) (by omega))
    (fun z p => by have := b _ p; omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.zero)
    (fun d => d.1.2 (.inl rfl)) (by omega) ?_
  unfold T
  rw [Gap.add _ (j:=2*a+(c-3)) (by omega) (by omega),
    pop0 (l:=2*a+(c-3)) (by intro z l _ p; have := b _ p; omega)]
  have o : pop (duo a c P (2*a) (a+2*(c-1))) (2*a) (2*a+(c-3))+1=
      pop P (2*a) (2*a+(c-3)) := popDrop (by omega) (by omega) h.origin (fun z l v => by
        rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have g := h.small s; unfold T at g; omega


#print axioms Harness.last
end
end NearPass.Switch
