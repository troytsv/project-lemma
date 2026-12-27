import WLink
import CTrace
namespace Current.Wide
inductive Wired : Page → List Tile → Prop
| stop {p} : final p=true → Wired p []
| more {p l r u w} : Edge u.t u.d p l r →
    (∀ b, offered u b → Wired (if b then r else l) w) → Wired p (u::w)

variable {p l r : Page} {w : List Tile} {u : Tile} {f : Feed}
         {e i x y z : Nat}

theorem Wired.zeroOne (a : Wired p w) (h : fits f) :
    run f w 0=0 ∧ run f w 1=1 := by
  induction a with
  | stop => exact ⟨rfl,rfl⟩
  | @more p l r u w d _ ih =>
    simp only [run,(d.stable (f u)).1,(d.stable (f u)).2]; exact ih _ (h u)

theorem Wired.join (a : Wired p w) (h : fits f)
    (k : sumRel p.plus i x y z=true) :
    (run f w z=1 ↔ run f w x=1 ∨ run f w y=1) := by
  induction a generalizing i x y z with
  | stop g =>
    simp only [final,Bool.and_eq_true,beq_iff_eq] at g
    simp only [sumRel,g.1.1,Nat.not_lt_zero,↓reduceIte,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at k
    simp only [run]
    rcases k with ((⟨rfl,rfl⟩|⟨v,rfl⟩)|⟨rfl,rfl⟩)
    · simp
    · rcases v with ((rfl|rfl)|rfl) <;> simp
    simp
  | @more p l r u w d _ ih =>
    obtain ⟨_,g⟩ := d.merge _ _ _ _ k (f u)
    rw [←apply_ite _] at g
    exact ih _ (h u) g

theorem Wired.cast (a : Wired p w) (h : fits f)
    (k : maskRel p.mask i e x y=true) :
    run f w y=run (ahead f e) w x := by
  induction a generalizing i x y with
  | stop g =>
    simp only [final,Bool.and_eq_true,beq_iff_eq] at g
    simp only [maskRel,g.1.2,Nat.not_lt_zero,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at k
    exact k.1
  | @more p l r u w d _ ih =>
    obtain ⟨_,g⟩ := d.skip _ _ _ _ k (f u)
    rw [←apply_ite _] at g
    exact ih _ (h u) g
end Current.Wide

