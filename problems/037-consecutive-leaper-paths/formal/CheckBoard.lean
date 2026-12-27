module

public import FullSpec
public import Adverse
public import Starting
public import Joint
public import Families

@[expose] public section
namespace CheckBoard
open Absolute

/-- Use only the absolute-distance interpretation, including the closing edge.
    "Inside" means not one of the two endpoints of a nonclosed listing. -/
theorem essential {r m : ℕ} {f : Fin m → Cell r (3*r+1)} {c : Bool}
    (hr : 3≤r) (p : Path f) (z : c=true → Cycle f)
    (eq : m=if c then Expected.cycleAnswer r (3*r+1) else Expected.pathAnswer r (3*r+1))
    (x : Cell r (3*r+1)) (band : Middle x ∨ (r≤x.2.val ∧ x.2.val≤2*r))
    (col : r%2=0 → (x.1.val+x.2.val)%2=1) :
    ∃ i : Fin m, (c=true ∨ (i.val≠0 ∧ i.val+1<m)) ∧ f i=x := by
  refine Thin.Square.mandatory (c:=c) hr (Compare.path.mp p)
    (fun h => (Compare.cycle.mp (z h)).2) (eq.trans ?_) x band col
  cases c
  · exact (Thin.square_values hr).1
  exact (Thin.square_values hr).2

/-- A starting colour and a starting point are different prescriptions. -/
theorem starts :
    ExternalSpec.shadeStart 4 13 1 123 ∧ ExternalSpec.shadeStart 4 13 0 122 ∧
    ¬ExternalSpec.shadeStart 4 13 0 123 ∧
    ExternalSpec.shadeStart 4 14 0 139 ∧ ExternalSpec.shadeStart 4 14 1 139 ∧
    ¬∃ f : Fin 123 → Cell 4 13, Path f ∧ f 0=(4,1) := by
  have start {n a : ℕ} := Thin.starting_color (r:=4) (a:=a) (n:=n) (by decide)
  have even := start (n:=13) (by decide) (a:=0) (by decide)
  refine ⟨(start (n:=13) (by decide) (a:=1) (by decide)).1,even.1,
    fun h => (by decide : ¬123≤122) (even.2 123 h),
    (start (n:=14) (by decide) (a:=0) (by decide)).1,
    (start (n:=14) (by decide) (a:=1) (by decide)).1,?_⟩
  rintro ⟨f,p,q⟩
  have a := (Thin.Square.forced_ends (r:=4) (by decide) (Compare.path.mp p) rfl 0 (.inl rfl)).1
  rw [q] at a
  exact a (by unfold Thin.Square.mid;decide)

/-- Consecutive steps straddling the first missing value in the six-element list. -/
theorem two_more :
    (∃ f : Fin 383 → Cell 7 24, Path f) ∧ (¬∃ f : Fin 384 → Cell 7 24, Path f) ∧
    (∃ f : Fin 486 → Cell 8 27, Path f) ∧ (¬∃ f : Fin 487 → Cell 8 27, Path f) := by
  have s := Compare.all 7 24 (by decide) (by decide)
  have t := Compare.all 8 27 (by decide) (by decide)
  refine ⟨s.1,?_,t.1,?_⟩
  · exact fun ⟨f,p⟩ => (by decide : ¬384≤383) (s.2.1 _ f p)
  exact fun ⟨f,p⟩ => (by decide : ¬487≤486) (t.2.1 _ f p)

end CheckBoard
