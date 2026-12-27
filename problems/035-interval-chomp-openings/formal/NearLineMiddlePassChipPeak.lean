import NearLineMiddlePassChipBare
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem upper2 (s : Size a c) (sw : Hinge.GuardedLaw a c) : Law a c (a-4) 2 := by
  intro P f
  have st:=f.stamp
  have b := f.retire s .y rfl rfl (voidZero s sw)
  exact f.dry s (st.not .p rfl) (fun p=>False.elim (st.not .z rfl p))
    (fun p=>False.elim (st.not .o rfl p)) (fun _=>f.c1 s (pen s) rfl)
    (exactEnds s (absent f .z rfl) (refute b.1) (absent f .x rfl) (absent f .o rfl))
    (fun p=>False.elim (st.not .x rfl p)) (fun _=>refute b.2)

theorem upper4 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) :
    Law a c (a-4) 4 := by
  have := s.width;have := s.offset
  intro P f
  have st:=f.stamp
  have b := f.retire s .x rfl rfl (voidZero s sw)
  refine f.dry s (st.not .p rfl) (fun p=>False.elim (st.not .z rfl p))
    (fun _=>st.has .x rfl) (fun _=>f.c1 s (pen s) rfl)
    (exactEnds s (absent f .z rfl) (absent f .y rfl) (refute b.1) (absent f .o rfl))
    ?_ (fun _=>refute b.2)
  intro _ t j h
  let Q := duo a c P (3*a+t) (4*a-5)
  apply refute (y:=4*a-5)
  refine ⟨survives (f.tip rfl) (by omega) (by omega),ch.x (P:=Q) (a-4) t ?_⟩
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),f.lo,f.hi,f.odd,
    fun _ l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ l r),
    fun _ l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.fullC _ l r),
    fun _ l r d=>(duoSame (by omega) (by omega) (by omega) (by have := d rfl;omega)).mpr
      (f.fullD _ l r d)⟩,j,h,
    st.preserves (fun _ _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),?_,
    fun _=>iff_of_false (fun p=>p.2 (.inl rfl)) (by decide),
    fun _ p=>f.noE s (st.not .p rfl) _ p.1.1⟩
  intro z l r;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.lowD _ l r)];omega

theorem Face.silent (s : Size a c) (f : Face a c i n P) (b d : Flag)
    (h : on n b) (g : on n d) (u : cleared n m b) (v : cleared m j d) (e : b≠d)
    (no : on n .p=false)
    (law : Law a c i j) : pair a c P (atPoint a c b) (atPoint a c d) := by
  apply f.double s b d h g u v e _ law
  have t := (f.toScar.play s (atBound s b).2.2).play s (atBound s d).2.2
  exact (t.flat s (fun p=>f.stamp.not .p no p.1.1)).symm ▸ rfl

theorem Face.onTop (f : Face a c i n P) (e : i=a-4) : P (4*a-5) ↔ true=true :=
  iff_of_true (f.tip e) rfl

theorem upper13 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) :
    Law a c (a-4) 13 := by
  intro P f
  have st:=f.stamp
  have b := f.retire s .z rfl rfl (bare12 s sw ch)
  have g := f.silent (m:=12) s .z .o rfl rfl rfl rfl (by decide) rfl (upper4 s sw ch)
  refine f.dry s (st.not .p rfl) (fun _=>by have := s.width;have := s.offset;unfold k;omega)
    (fun _=>st.has .x rfl) (fun p=>False.elim (p (st.has .o rfl)))
    (exactEnds s (refute g.1) (absent f .y rfl) (f.rejectX s rfl rfl) (refute g.2))
    ?_ (fun _=>refute b.2)
  intro _ t j h
  by_cases e : Inner c t
  · exact f.chip s st .o rfl rfl rfl f.onTop j h (ch.zt t e)
  exact f.chip s st .z rfl rfl rfl f.onTop j h (ch.xt t e)

theorem upper14 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) :
    Law a c (a-4) 14 := by
  intro P f
  have st:=f.stamp
  have b := f.retire s .y rfl rfl (bare12 s sw ch)
  have g := f.silent (m:=12) s .y .o rfl rfl rfl rfl (by decide) rfl (upper4 s sw ch)
  refine f.dry s (st.not .p rfl) (fun p=>False.elim (st.not .z rfl p))
    (fun _=>st.has .x rfl) (fun p=>False.elim (p (st.has .o rfl)))
    (exactEnds s (absent f .z rfl) (refute g.1) (f.rejectX s rfl rfl) (refute g.2))
    ?_ (fun _=>refute b.2)
  intro _ t j h
  by_cases e : Inner c t
  · exact f.chip s st .o rfl rfl rfl f.onTop j h (ch.yt t)
  exact f.chip s st .y rfl rfl rfl f.onTop j h (ch.xt t e)

theorem upper7 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) :
    Law a c (a-4) 7 := by
  have := s.width;have := s.offset
  intro P f
  have st:=f.stamp
  have b := f.retire s .z rfl rfl (bare6 s sw ch)
  have g := f.silent (m:=6) s .z .y rfl rfl rfl rfl (by decide) rfl (upper4 s sw ch)
  have z := f.silent (m:=6) s .z .x rfl rfl rfl rfl (by decide) rfl (upper2 s sw)
  exact f.dry s (st.not .p rfl) (fun _=>by unfold k;omega)
    (fun _=>st.has .x rfl) (fun _=>f.third s (thirdLaw s) (by unfold k;omega) rfl rfl rfl rfl)
    (exactEnds s (refute g.1) (refute g.2) (refute z.2) (absent f .o rfl))
    (fun _ t j h=>f.chip s st .z rfl rfl rfl f.onTop j h (ch.yt t)) (fun _=>refute b.2)

theorem peak (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c)
    (ch : Chips a c) : Peak a c := by
  have := s.width;have := s.offset
  exact ⟨voidZero s sw,bare5 s sw cover ch (by unfold k;omega),bare6 s sw ch,bare12 s sw ch,
    bare15 s sw ch (by unfold k;omega),upper4 s sw ch,upper2 s sw,upper13 s sw ch,upper14 s sw ch,upper7 s sw ch⟩
#print axioms peak

end
end NearPass.Index
