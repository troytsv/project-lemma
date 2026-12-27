import NearLineMiddleLowCPad
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Pad.high (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Pad a c P) (l : c-2≤i) (v : i<a)
    (p : P (a+i)) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset
  let Q := duo a c P (a+i) (a+2)
  have n : above a Q+2=above a P := duoCount p u.two (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have d : U a Q (c-2)+1=U a P (c-2) := by
    have k : U a (cut a c P (a+i)) (c-2)=U a P (c-2) := cPop (by omega) (by omega)
    rw [←k]
    exact dPop (by omega) (by omega) (by omega) (survives u.two (by omega) (by omega))
  have v' := u.low;have n' := u.n
  have b : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.twin.2.1
  have f : Frame a c Q := duoFrame u.twin.1 (by omega) (by omega)
  refine done (survives u.two (by omega) (by omega)) (alone (P:=Q) s ll hl hh f ?_ b
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.twin.2.2.2.1)
    (by omega) (aQuiet s ll hl f b ?_) (u.rule s ll l v))
  · intro z t
    by_cases j : z<2*a
    · omega
    have := u.twin.2.2.2.2.2 _ t.1.1 (by omega)
    unfold Q duo cut D at t; omega
  intro x r h a1
  left
  by_cases w : x<c-3
  · obtain ⟨z,g⟩ : ∃ z, (z=2*a-2 ∨ z=2*a-3) ∧ z≠a+i := by
      by_cases m : a+i=2*a-2
      · exact ⟨2*a-3,by omega⟩
      exact ⟨2*a-2,by omega⟩
    have q : Q z := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (u.full _ (by unfold k; omega) (by omega))
    have := oneAt a1 (l:=a+k a c+x) (r:=2*a) (by unfold k;omega)
      (by omega) (by unfold k;omega) (by omega) h q;omega
  have t : U a Q x=U a Q (c-2) := by
    unfold U;rw [Gap.add Q (j:=a+x) (r:=a+(c-2)) (by omega) (by omega)]
    rw [pop0 (l:=a+x) (by
      intro z b d p; exact u.gap ((show z=a+(c-3) by omega) ▸ p.1.1)),Nat.add_zero]
  omega

theorem Pad.middle (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Pad a c P)
    (w : x=a+1 ∨ x=a+2 ∨ x=2*a) (p : P x) :
    ¬Loss a c off (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨y,t⟩ : ∃ y, (x=2*a ∧ y=a+1) ∨ ((x=a+1 ∨ x=a+2) ∧ y=2*a) := by
    by_cases g : x=2*a
    · exact ⟨a+1,by omega⟩
    exact ⟨2*a,by omega⟩
  have q : P y := by
    rcases t with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact u.twin.2.2.1
    exact u.twin.2.2.2.1
  have m : above a (duo a c P x y)+1=above a P := by
    rcases t with ⟨rfl,rfl⟩|⟨j,rfl⟩
    · rw [swapped]
      have n : above a (cut a c P (a+1))+1=above a P := dPop (by omega) (by omega) (by omega) q
      unfold above duo; rw [cPop (by omega) (by omega)];exact n
    have n : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) (by omega) p
    unfold above duo; rw [cPop (by omega) (by omega)];exact n
  have bd : ∀ z, duo a c P x y z → z<2*a := by
    intro z h
    by_cases j : z<2*a
    · exact j
    have := u.twin.2.2.2.2.2 _ h.1.1 (by omega)
    unfold duo cut D at h; omega
  have f := duoFrame (x:=x) (y:=y) u.twin.1 (by omega) (by omega)
  have := u.n
  exact done (survives q (by omega) (by omega)) ((hh.pure f bd).mpr
    ⟨by omega,free0 s ll hl f ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      u.twin.2.1) (by intro h;have := bd _ h;omega)⟩)

end
end NearPass.LowC
