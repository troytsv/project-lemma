import EvenBaseBoard
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

theorem Core.fromSmall (g : Grid a c k d) (s : Core a c k d t P)
    (ir : r<i) (lo : c<i) (u : i≤t) (o : i%2=1) (ev : r%2=0 ∨ r+c≤i+1) :
    early a c (cut a c P (2*a+r)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  apply earlyLate (i:=i) g (s.front.cutAt (by omega)) (by omega) (by omega)
  · have p := popDrop (l:=2*a) (r:=2*a+i) (x:=2*a+r) (Q:=cut a c P (2*a+r))
        (P:=P) (by omega) (by omega) ((s.row _ (by omega) (by omega)).mpr (by omega)) (by
          intro z l h; exact and_congr_right (fun _ => by unfold D; omega))
    have e := Core.preLo g s u
    unfold pre at *
    omega
  unfold win
  rw [truncate (v:=3*a+r) (by
    intro z l h
    have e := s.lower (x:=z) (by omega) (by omega)
    unfold cut D
    by_cases p : t+1=k ∧ z+1=3*a+t
    · omega
    rw [e (by omega)]
    omega)]
  omega

theorem Core.fromEnd (g : Grid a c k d) (s : Core a c k d t P)
    (u : t<k) (hi : r<k) (ne : r≠t) (odd : r%2=1 ∨ t<r) :
    early a c (cut a c P (2*a+r)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  apply earlyLate (i:=k) g (s.front.cutAt (by omega)) (by omega) (by omega)
  · have p := popDrop (l:=2*a) (r:=2*a+k) (x:=2*a+r) (Q:=cut a c P (2*a+r))
        (P:=P) (by omega) (by omega) ((s.row _ (by omega) (by omega)).mpr (by omega)) (by
          intro z l h; exact and_congr_right (fun _ => by unfold D; omega))
    have e := Core.preHi g s u (Nat.le_refl k)
    unfold pre at *
    omega
  unfold win
  rw [truncate (v:=3*a+min t r) (by
    intro z l h
    have e := s.lower (x:=z) (by omega) (by omega)
    unfold cut D
    by_cases p : t+1=k ∧ z+1=3*a+t
    · omega
    rw [e (by omega)]
    omega)]
  omega

theorem Core.markA (g : Grid a c k d) (s : Core a c k d t P)
    (u : r<k) (ne : r≠t) (allowed : t<k ∨ r%2=0 ∨ r<d) :
    early a c (cut a c P (2*a+r)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  by_cases h : t<r ∨ (r%2=1 ∧ t<k)
  · exact Core.fromEnd g s (by omega) u ne (by omega)
  by_cases e : r%2=0
  · exact Core.fromSmall (i:=max (c+1) (r+1)) g s (by omega) (by omega)
      (by omega) (by omega) (.inl e)
  exact Core.fromSmall (i:=r+c) g s (by omega) (by omega) (by omega) (by omega) (.inr (by omega))

theorem Core.markB (g : Grid a c k d) (s : Core a c k d t P)
    (l : k<r) (u : r<a) : early a c (cut a c P (2*a+r)) := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  refine ⟨a,by omega,(zero g (s.front.cutAt (by omega))).mpr ?_⟩
  have h := noOne (x:=2*a+r) (l:=2*a+k+1) (u:=3*a) (P:=cut a c P (2*a+r))
    (by omega) (by omega) (by
      intro z m n
      unfold cut D
      rw [and_iff_right ((s.row z (by omega) n).mpr (by omega))]
      omega)
  omega

end
end EvenBase
