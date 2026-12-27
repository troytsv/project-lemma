import NearLineMiddlePassLong
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor

def SpineShape (a c : Nat) (P : Board) :=
  Domino P (3*a) (3*a+(c-3)) ∧ P (3*a+(c-3)) ∧ ¬P (3*a+(c-2))

theorem Core.courtReply (s : Size a c) (f : Core a c i P)
    (pr : Pen.Law a c) (pattern : SpineShape a c P)
    (l : c-1<t) (u : t<(c-2)+(c-1)) (e : t%2=0)
    (g : LowParity a c t P%2=1) :
    goodAt a c off (cut a c P (a+t)) (a+(c-1)) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (a+t) (a+(c-1))
  obtain ⟨d,p,n⟩ := pattern
  have w : ∀ z, 3*a≤z → (Q z ↔ P z ∧ 3*a+(t-(c-1))≤z ∧ z<3*a+(c-2)) := by
    intro z j;unfold Q;rw [duoEq];apply and_congr_right;intro v
    have : z≠3*a+(c-2) := fun h=>n (h ▸ v)
    unfold D;omega
  have g' : pop P (3*a+(t-(c-1))) (3*a+(c-3))%2=0 := by
    unfold LowParity at g
    rw [Gap.add _ (j:=3*a+(c-3)) (by omega) (by omega),
      popSingle (l:=3*a+(c-3)) (by omega) (by omega) p (by intros;omega)] at g
    omega
  have r : ∀ z, a≤z → z<2*a+(c-1) → P z := by
    intro z j v
    by_cases h : z<2*a
    · exact f.fullB _ j h
    exact f.before s (by omega) (by omega)
  have h := Wing.makeCourt s f.toFrame l (by omega) r w p g
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),
    corner (P:=Q) (j:=t-(c-1)) s pr h (by omega) (by omega) (by omega) ?_ ?_⟩
  · intro z b;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  apply crop d (by omega) (by omega) (by omega) g'
  intro z j b;rw [w _ j];exact and_congr_right (fun _=>by omega)

theorem Core.spineTip (s : Size a c) (f : Core a c i P)
    (pattern : SpineShape a c P) (n : ¬P (3*a-1)) :
    pair a c P (a+(c-2)) (3*a+(c-3)) := by
  have := s.width;have := s.offset;have := s.even
  apply f.stepD s (by omega) (by omega) (by omega) (fun _=>n) (by omega) (by omega) pattern.2.1
  refine .inl ⟨by omega,?_,.inl rfl⟩
  have := evenStrip pattern.1 (by omega)
  unfold LowParity
  rw [show 3*a+(c-2-(c-1))=3*a by omega,Gap.add _ (j:=3*a+(c-3)) (by omega) (by omega),
    popSingle (l:=3*a+(c-3)) (by omega) (by omega) pattern.2.1 (by intros;omega)]
  omega

theorem Core.spineB (s : Size a c) (pr : Pen.Law a c) (f : Core a c i P)
    (pattern : SpineShape a c P) (last : ¬goodAt a c off P (2*a-1)) (w : x<2*a) :
    ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even
  refine f.noB s ?_ (fun n=>refute (f.spineTip s pattern n).1) ?_ last w
  · intro t l u e;apply f.tiny s l u e
    rw [show 3*a+(t-1)=3*a+t-1 by omega]
    exact pattern.1.punch (by omega) (by omega) (by omega)
  intro t l u e
  by_cases h : LowParity a c t P%2=0
  · exact f.skip s (by omega) u e pattern.2.2 h
  exact refute (f.courtReply s pr pattern l u e (by omega))
#print axioms Core.spineB

end
end NearPass.Fold
