import NearLineMiddleSwitchBCut
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Case.loss (s : Size a c) (u : Case a c q v x P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have :=u.lower;have :=u.upper
  rcases u.kind with r|⟨w,d⟩
  · refine (spine s).second (u.second s u.toFrame (fun _ _=>Iff.rfl) ?_)
    intro z l;by_cases h : z<3*a+v
    · exact r _ l h
    exact iff_of_false (fun p=>h (u.tail _ p l).2) (by omega)
  have f:=u.replace s w
  have b :=(u.row a (by omega) (by omega)).mpr (by omega)
  have t (i : Nat) (l : v≤i) (r : i≤a) : T a P i=v:=by
    unfold T;rw [Gap.add _ (j:=2*a+v) (by omega) (by omega),
      popfull (r:=2*a+v) (by intro z l r;exact (u.line _ l (by omega)).mpr r),
      pop0 (l:=2*a+v) (by intro z l r;rw [u.line _ (by omega) (by omega)];omega)]
    omega
  have n : above a P=above a (substitute a v P):=by
    apply popEq;intro z l r;unfold substitute;rw [or_iff_left (by omega),and_iff_left (by omega)]
  have b' : AFree a c P:=by
    refine LowC.aQuiet s (lowLaw s) (common s).high u.toFrame b ?_
    intro i l h p
    unfold H at h
    rw [popfull (by intro z b r;exact (u.row _ (by omega) r).mpr (by omega))] at h
    right;rw [t _ (by omega) (by omega)];omega
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨y,p,g⟩
  by_cases j : y<a
  · exact b' _ j ⟨p,g⟩
  by_cases l : y<2*a
  · exact u.attackB s w d (by omega) l p g
  by_cases r : y<3*a
  · refine Mid.meetC s (common s).hall u.toFrame b ?_ (n.symm ▸ (f.counts s).2)
      (by rw [t a (by omega) (by omega)];omega)
      ((u.line _ (by omega) (by omega)).mpr (by omega)) (by omega) r p g
    intro z p
    by_cases h : z<2*a
    · omega
    by_cases h : z<3*a
    · have := (u.line _ (by omega) h).mp p;omega
    have := u.tail _ p (by omega);omega
  have e := (d y (by omega) (u.tail _ p (by omega)).2).mp p
  subst y;exact (recursion.mp g).2 ⟨_,(u.special s w d).2⟩

theorem ready (s : Size a c) : RowReady a c := by
  intro q v P x u l r _
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  exact done (survives ((u.row (a+v) (by omega) (by omega)).mpr (by omega)) (by omega) (by omega))
    ((u.caseAt s l r).loss s)

theorem law (s : Size a c) : Law a c :=
  fun u=>u.loss s (ready s)

#print axioms Case.loss
#print axioms law
end
end NearPass.Switch
