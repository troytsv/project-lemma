import NearLineMiddlePassTableLast
import NearLineMiddlePassCourtWin
import NearLineMiddleProtectedTwoClose
import NearLineMiddleLowCExit
import NearLineMiddleAnchorLaw
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

theorem highRule (s : Size a c) : HighLaw a c := (common s).high
theorem prot (s : Size a c) : ProtectedLaw a c := protectedLaw s (lowLaw s) (highRule s) (common s).hall
theorem double (s : Size a c) : TwoRowsLaw a c := by
  intro P f;exact twoRowsLaw s (lowLaw s) (highRule s) f
theorem ex2 (s : Size a c) : Exit2Law a c := by
  intro P h i f;exact exit2Law s (lowLaw s) (highRule s) (prot s) (double s) f
theorem shortRule (s : Size a c) : ShortLaw a c :=
  shortLaw s (lowLaw s) (highRule s) (common s).hall
    (extendedE s (lowLaw s) (highRule s) (common s).hall)

theorem packet (s : Size a c) : PacketLaw a c := by
  intro P y f
  exact Anchor.packetLaw s (lowLaw s) (highRule s) (common s).hall (shortRule s) (prot s) (origin s) f

theorem State.middleB (s : Size a c) (v : State a c n P)
    (l : c-1≤i) (r : i<(c-2)+(c-1)) :
    ¬goodAt a c off P (a+i) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have g := common s
  have f : Zone a c (fill a c P) := v.lower s
  by_cases o : i%2=1
  · have h := f.bOdd s g.hall l r o
    have d : goodAt a c off (cut a c P (a+i)) (2*a) := by
      refine ⟨⟨v.prefixC _ (by omega) (by omega),h.1.2⟩,?_⟩
      have w : duo a c (fill a c P) (a+i) (2*a)=duo a c P (a+i) (2*a) := by
        funext z;apply propext;rw [duoEq,duoEq]
        exact ⟨fun t=>⟨t.1.resolve_right (by intro e;apply t.2.2;unfold D;omega),t.2⟩,fun t=>⟨.inl t.1,t.2⟩⟩
      change Loss a c off (duo a c P _ _)
      rw [←w];exact h.2
    exact refute d
  by_cases d : n=n1
  · subst n
    exact refute (Wing.courtAttack s v.toFrame l r (by omega)
      (fun _ j u=>v.prefixC _ j (by omega)) (fun p=>Bool.false_ne_true (v.pin.2.2.2.2.1.mp p))
      (v.prefixD _ (by omega) (by omega) (by omega)) (by
        intro x j k t
        exact iff_of_true (v.prefixD _ (by omega) (by omega) (by omega))
          (v.prefixD _ (by omega) (by omega) (by omega))))
  exact refute ((v.zone d).dPair s g.mid g.pt (x:=i-(c-1)) (j:=i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1

theorem State.front (s : Size a c) (v : State a c n P) (l : x<2*a) :
    ¬goodAt a c off P x := by
  have := s.width; have := s.offset;have := s.odd;have := s.even
  by_cases g : x<a
  · intro t
    exact refute (repliesA s v.field v.base (fun _ j=>v.prefixC _ (by omega) (by omega)) t.1 g) t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  by_cases r : i=a-1
  · rw [show a+i=2*a-1 by omega];exact v.last s (ex2 s)
  by_cases t : i=a-2
  · rw [show a+i=2*a-2 by omega];exact refute (penultimate s v.field v.base (v.bRow s))
  have f : Zone a c (fill a c P) := v.lower s
  by_cases u : i≤c-2
  · by_cases m : i=0
    · subst i
      have h := f.b0 s
      rw [fillAttack (by unfold D;omega)] at h
      exact refute h
    by_cases d : i%2=0
    · exact v.normal s (by omega) u d
    exact refute (initialOdd s v.field v.base (v.bRow s) (by omega) (by omega) (by omega))
  by_cases b : i<(c-2)+(c-1)
  · exact v.middleB s (by omega) b
  by_cases z : i=(c-2)+(c-1)
  · have g : ProtectedTarget a c := (common s).pt
    have j : ∀ z, cut a c P (a+i) z → z<2*a+i ∨
        3*a+(i-(c-1))≤z ∧ z<3*a+i := by
      intro z p;have := p.2;unfold D at this;omega
    rintro ⟨_,w⟩
    have low : ∀ z, 2*a≤z → z<2*a+i → cut a c P (a+i) z :=
      fun _ j t=>survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega)
    have h := (g (j:=i) (v.toFrame.keep (by omega)) (by omega) (by omega)
      (by intro y j; rw [cut,and_iff_right (v.prefixC _ (by omega) (by omega))];unfold D;omega)
      (fun _ g=> low _ (by omega) (by omega)) j).mp w
    unfold T at h
    rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),popfull low,pop0 (l:=2*a+i)
      (by intro z h v p;have := j _ p;omega)] at h
    omega
  intro w
  apply f.noMiddle s (common s).pt (by omega : (c-2)+(c-1)≤i) (by omega)
  refine ⟨.inl w.1,?_⟩
  rw [fillAttack (by unfold D;omega)]
  exact w.2

#print axioms State.front

end
end NearPass.Table
