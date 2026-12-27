import NearLineMiddlePassThird
import NearLineMiddleAnchorPenActive
import NearLineMiddleProtectedHingeNeutral
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem pen (s : Size a c) : Anchor.Pen.Law a c :=
  Anchor.Pen.law s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
    (Table.double s) (Table.origin s)

theorem Scar.noFlag (s : Size a c) (f : Scar a c i P)
    (l : c-1<t) (h : t<(c-2)+(c-1)) (e : t%2=0)
    (u : ¬P (3*a+(c-2))) : Quiet a c P (a+t) := by
  have := s.width;have := s.offset;have := s.even
  let Q := cut a c P (3*a)
  have g : Scar a c i Q := f.play s (.inl (by omega))
  have d : SpineShape a c Q := by
    exact ⟨⟨3*a,by omega,by omega,rfl,by intro z j q;omega,fun p=>p.2 (.inl rfl),
      fun _ j k h=>iff_of_true (g.lowD _ (by omega) (by omega)) (g.lowD _ (by omega) (by omega))⟩,
      g.lowD _ (by omega) (by omega),fun p=>u p.1⟩
  have w : LowParity a c t Q%2=1 := by
    unfold LowParity;rw [popfull (fun _ j r=>g.lowD _ (by omega) r)];omega
  have y := refute (g.courtReply s (pen s) d l h e w)
  have b : cut a c Q (a+t)=cut a c P (a+t) := by
    funext z; apply propext;unfold Q cut
    refine ⟨fun p=>⟨p.1.1,p.2⟩,fun p=>⟨⟨p.1,?_⟩,p.2⟩⟩
    have := p.2;unfold D at *;omega
  intro p
  exact y ⟨survives p.1 (by omega) (by omega),by rw [b];exact p.2⟩

theorem Scar.dry (s : Size a c) (f : Scar a c i P) (u : ¬P (3*a+(c-2)))
    (q : P (3*a-3) → k a c<i) (g : P (3*a) → P (3*a-1))
    (c1 : ¬P (3*a) → Quiet a c P (2*a+1))
    (endC : ∀ z, 3*a-3≤z → z≤3*a → Quiet a c P z)
    (low : P (3*a-1) → ∀ t, 0<t → t<c-2 → Quiet a c P (3*a+t))
    (top : i=a-4 → Quiet a c P (4*a-5)) :
    Loss a c off P := by
  have := s.width;have := s.offset
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨x,w⟩
  by_cases l : x<2*a
  · exact f.noB s (fun _ j h d=>f.lowB s j h d)
      (fun n=>refute (f.atP s n (mt g n) (by omega : 1≤1) (by omega)).1)
      (fun _ j h d=>f.noFlag s j h d u) (f.last s q) l w
  by_cases b : x<3*a-3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    have ne := (f.fullC _ (by omega) b).mp w.1
    by_cases r : j<c-2
    · by_cases d : j%2=0 ∨ P (3*a+(j-1))
      · exact f.shallow s r d w
      by_cases h : j=1
      · subst j;exact c1 (fun p=>d (.inr (by simpa using p))) w
      exact False.elim (d (.inr (f.lowD _ (by omega) (by omega))))
    obtain ⟨_,p⟩ := f.cReply s (by omega : c-2≤j) (by omega) (by omega)
    exact refute p.2 w
  by_cases j : x≤3*a
  · exact endC x (by omega) j w
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  by_cases r : d<c-2
  · by_cases a : P (3*a-1)
    · exact low a d (by omega) r w
    exact refute (f.atP s a (mt g a) (by omega) r).2 w
  by_cases h : d=c-2
  · subst d;exact u w.1
  have := f.noD s w.1 (by omega) (f.noE s u _ w.1)
  by_cases y : 3*a+d=4*a-5
  · rw [y] at w;exact top (by have := f.hi;omega) w
  obtain ⟨_,m⟩ := f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w

#print axioms Scar.dry

end
end NearPass.Index
