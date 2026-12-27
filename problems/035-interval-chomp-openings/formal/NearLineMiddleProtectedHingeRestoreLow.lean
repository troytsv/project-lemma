import NearLineMiddleProtectedHingeLower
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.restore (s : Size a c) (u : Split a c r P)
    (g : Neutral a c P) (x : P (2*a+i)) (h : r<i) (v : i+1<c-2) (e : i%2=0) :
    GuardedSplit a c r (duo a c P (a+i) (a+i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.top;have := u.odd
  have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (a+i+1)
  have eq (z : Nat) (b : a+(c-2)≤z) (d : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have above (z : Nat) (b : 2*a≤z) (d : z<2*a+k a c) :
      Q z ↔ P z ∧ z<2*a+i := by
    unfold Q;rw [duoEq];exact and_congr_right (fun _=>by unfold D;omega)
  have cen : pop Q (a+(c-2)) (a+2*(c-1))=pop P (a+(c-2)) (a+2*(c-1)) :=
    popEq (fun _ _ _=>eq _ (by omega) (by omega))
  change GuardedSplit a c r Q
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.odd,u.top,
    fun j w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row j w),
    u.bp.drop (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega),
    fun _ b d=>(eq _ (by omega) d).mpr (u.high _ b d),cen.symm ▸ u.center,
    fun _ j=>(above _ (by omega) (by omega)).mpr ⟨u.cols _ j,by omega⟩,fun y=>u.gap y.1.1,
    u.cp.restrict (by omega) (fun _ _ _=>above _ (by omega) (by omega)) (by omega),
    u.strip.byEq (by omega) ?_,fun _ p=>u.bound _ p.1.1,u.styleLow s x h v e⟩,
    g.same (fun _ j _=>eq _ j (by omega)) (fun _ p=>p.1.1)⟩
  intro z b j;unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega)

theorem Split.farOdd (s : Size a c) (tl : TwoRowsLaw a c) (u : Split a c r P)
    (h : 2≤i) (v : i<r) (e : i%2=0) (d : Anchor.far a c (cut a c P (a+i))%2=1) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.top;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (a+i) (2*a)
  let R:=cut a c P (a+i)
  have p := u.row i (by omega)
  have q : R (2*a) := survives (u.cols 0 u.pos) (by omega) (by omega)
  have b : Rows a c Q := by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),?_ ,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row 0 (by omega)),
      fun p=>p.2 (.inl rfl)⟩
    intro z p;have :=u.bound _ p.1.1;have :=p.2;unfold D at this;omega
  have eb : above a Q%2=0 := by
    have v : above a R+1=above a P :=dPop (by omega) (by omega) (by omega) p
    have g : above a Q=above a R := cPop (by omega) (by omega)
    have := u.total s;omega
  have ec : T a Q a%2=0 := by
    have y : T a Q a+1=T a R a := dPop (by omega) (by omega) (by omega) q
    have n : L a c R=i := by
      unfold L;rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
        popfull (r:=2*a+i) (by intro z h j;obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;exact survives (u.cols _ (by omega)) (by omega) (by omega)),
        pop0 (by intro z l h p;have := p.2;unfold D at this;omega)];omega
    change F a c R%2=1 at d
    rw [counts s R] at y;omega
  refine done q ((tl b).mpr (Two.oddMin (b:=1) eb ec ⟨⟨by omega,?_⟩,?_⟩ rfl))
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.cols _ (by omega))
  intro z p;have :=p.2.2;unfold D at this;omega

#print axioms Split.restore
#print axioms Split.farOdd
end
end NearPass.Hinge
