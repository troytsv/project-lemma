import NearLineMiddlePassChipRidge
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem bare6 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) : VoidLaw a c i 6 := by
  have := s.width;have := s.offset
  intro P f st d
  have v : Basis a c i 6 P := ⟨f,st,d⟩
  have g := v.twice (m:=4) s .y .x rfl rfl rfl rfl (by decide) (double0 s sw)
  refine f.dry s (st.not .p rfl) (fun h=>False.elim (st.not .z rfl h)) (fun _=>st.has .x rfl) ?_
    (exactEnds s (fun w=>st.not .z rfl w.1) (refute g.1) (refute g.2) (fun w=>st.not .o rfl w.1))
    (fun _ t j h=>f.chip s st .y rfl rfl rfl v.off j h (ch.x i t))
    (fun e p=>d e p.1)
  intro o
  by_cases r : i=a-4
  · subst i
    exact f.none s sw (st.not .z rfl) (iff_of_true (st.has .y rfl) (st.has .x rfl)) o
  exact refute (f.pen s (pen s) (by omega : 1<c-3) rfl (st.not .z rfl) (by omega))

theorem bare12 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c) : VoidLaw a c i 12 := by
  intro P f st d
  have v : Basis a c i 12 P := ⟨f,st,d⟩
  have g := v.twice (m:=4) s .o .x rfl rfl rfl rfl (by decide) (double0 s sw)
  exact f.dry s (st.not .p rfl) (fun h=>False.elim (st.not .z rfl h)) (fun _=>st.has .x rfl)
    (fun o=>False.elim (o (st.has .o rfl)))
    (exactEnds s (fun w=>st.not .z rfl w.1) (fun w=>st.not .y rfl w.1) (refute g.2) (refute g.1))
    (fun _ t j h=>f.chip s st .o rfl rfl rfl v.off j h (ch.x i t))
    (fun e p=>d e p.1)

theorem bare15 (s : Size a c) (sw : Hinge.GuardedLaw a c) (ch : Chips a c)
    (l : k a c+3≤i) : VoidLaw a c i 15 := by
  intro P f st d
  have v : Basis a c i 15 P := ⟨f,st,d⟩
  have g := v.twice (m:=14) s .z .y rfl rfl rfl rfl (by decide) (bare12 s sw ch)
  have w := v.twice (m:=14) s .z .o rfl rfl rfl rfl (by decide) (bare6 s sw ch)
  have b := f.xPair s (st.has .o rfl) (st.has .x rfl)
  refine f.dry s (st.not .p rfl) (fun _=>by omega) (fun _=>st.has .x rfl)
    (fun o=>False.elim (o (st.has .o rfl)))
    (exactEnds s (refute g.1) (refute g.2) (refute b.2) (refute w.2)) ?_
    (fun e p=>d e p.1)
  intro _ t j h
  by_cases e : Inner c t
  · exact f.chip s st .o rfl rfl rfl v.off j h (ch.full i t l e)
  exact f.chip s st .z rfl rfl rfl v.off j h (ch.minus i t l e)

theorem short (s : Size a c) (sw : Hinge.GuardedLaw a c) (cover : CoverLaw a c)
    (ch : Chips a c) : Short a c :=
  ⟨fun _ l r _=>dryZY s cover l r,
    fun _ l r _=>Blank.present s r (bare5 s sw cover ch l),
    fun _ _ r _=>Blank.present s r (bare6 s sw ch),
    fun _ _ r _=>Blank.present s r (bare12 s sw ch),
    fun _ l r _=>Blank.present s r (bare15 s sw ch l),
    fun l _ f=>f.third s (thirdLaw s) l rfl rfl rfl rfl⟩

#print axioms short

end
end NearPass.Index
