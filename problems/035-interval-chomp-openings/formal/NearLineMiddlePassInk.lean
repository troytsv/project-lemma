import NearLineMiddlePassOutcome
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name

structure Panel (a c : Nat) (m : Marks) (P : Board) extends Frame a c P where
  prefixC : ∀ z, a≤z → z<3*a-3 → P z
  prefixD : ∀ z, 3*a<z → z<4*a-3 → z≠3*a+(c-2) → P z
  skip : ¬P (4*a-1)
  roof : ∀ z, P z → z≤5*a-2
  matchUp : marks a c P=m

variable {m : Marks} {n : Name}

theorem State.panel (u : State a c n P) : Panel a c (flags n) P :=
  ⟨u.toFrame,u.prefixC,u.prefixD,u.skip,u.roof,u.matchUp⟩

theorem Panel.state (u : Panel a c (flags n) P) : State a c n P :=
  ⟨u.toFrame,u.prefixC,u.prefixD,u.skip,u.roof,u.matchUp⟩

def ink (a c x : Nat) (f : Marks) : Marks :=
  ⟨f.z && decide (x≠3*a-3),f.y && decide (x≠3*a-2),f.x && decide (x≠3*a-1),
   f.o && decide (x≠3*a),f.p && decide (x≠3*a+(c-2)),
   f.j && decide (x≠4*a-3 ∧ x≠3*a-3),
   f.k && decide (x≠4*a-2 ∧ x≠3*a-3 ∧ x≠3*a-2)⟩

theorem inkEq (s : Size a c) (l : 3*a-3≤x) :
    marks a c (cut a c P x)=ink a c x (marks a c P) := by
  have := s.width;have := s.offset
  simp only [marks,ink,Marks.mk.injEq]
  repeat' apply And.intro
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    unfold cut D
    constructor <;> intro t <;> exact ⟨t.1,by omega⟩

theorem Panel.next (s : Size a c) (h : Panel a c m P)
    (l : 3*a-3≤x) (u : x≤3*a ∨ x=3*a+(c-2) ∨ 4*a-3≤x) :
    Panel a c (ink a c x m) (cut a c P x) := by
  have := s.width;have := s.offset
  refine ⟨h.toFrame.keep (by omega),fun _ j v => survives (h.prefixC _ j v) (by omega) (by omega),
    fun _ j v w => survives (h.prefixD _ j v w) (by omega) (by omega),fun p=> h.skip p.1,
    fun _ p => h.roof _ p.1,?_⟩
  rw [inkEq s l,h.matchUp]

theorem State.e (s : Size a c) (h : State a c n P) (l : 4*a≤x) :
    State a c n (cut a c P x) := by
  have := s.width;have := s.offset
  apply Panel.state
  have t := h.panel.next s (x:=x) (by omega) (by omega)
  have eq : ink a c x (flags n)=flags n := by
    unfold ink; simp only [decide_eq_true (show x≠3*a-3 by omega),
      decide_eq_true (show x≠3*a-2 by omega),decide_eq_true (show x≠3*a-1 by omega),
      decide_eq_true (show x≠3*a by omega),decide_eq_true (show x≠3*a+(c-2) by omega),
      decide_eq_true (show x≠4*a-3 ∧ x≠3*a-3 by omega),
      decide_eq_true (show x≠4*a-2 ∧ x≠3*a-3 ∧ x≠3*a-2 by omega),Bool.and_true]
  rw [eq] at t; exact t

end
end NearPass.Table
