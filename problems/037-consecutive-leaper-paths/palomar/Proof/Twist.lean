module

public import Proof.Weave

@[expose] public section

namespace Thin.Fold
namespace Twisted

-- Follow each pair of rows to the right, except that an even diagonal
-- point goes back to the preceding pair. The origin stays isolated.
private def along (x : Dot) : Dot :=
  if x.1=x.2 ∧ x.1%2=0 then (x.1-1,x.2-1)
  else (x.1+1-2*(x.1%2),x.2+1)

private def prior (x : Dot) : Dot :=
  if x.1=x.2 ∧ x.1%2=1 then (x.1+1,x.2+1)
  else (x.1+1-2*(x.1%2),x.2-1)

private abbrev runs (t : Int) (x : Dot) : Prop :=
  (x.1≠0 ∨ x.2≠0) ∧ (x.2<t-1 ∨ x.1=x.2)

private def step (t : Int) (x y : Dot) : Prop :=
  region 0 (t+3) t 0 x ∧ runs t x ∧ y=along x

-- Subtracting twice the pair index makes even the backward join advance.
private def rank (t : Int) (x : Dot) : Nat :=
  (t+3+x.2-x.1+x.1%2).toNat

private def cost (t : Int) : Dot → Int :=
  tips t (fun k => bit (k%2=0 ∧ k≠t-1)) (fun k => bit (k%2=0) + bit (k=0))

private theorem advance {t : Int} (_lo : 5 ≤ t) (odd : t%2=1) {x : Dot}
    (hx : region 0 (t+3) t 0 x) (go : runs t x) :
    region 0 (t+3) t 0 (along x) ∧ ThinWrap.diag x (along x) ∧
    0 < (along x).2 ∧ prior (along x) = x ∧ rank t x < rank t (along x) := by
  rcases x with ⟨k,j⟩
  simp only [region, runs] at hx go
  unfold along
  split <;> simp only [region, ThinWrap.diag, prior, rank]
  all_goals split <;> simp only [Prod.mk.injEq,true_or,and_true] <;> omega

private theorem retreat {t : Int} (_lo : 5 ≤ t) (odd : t%2=1) {x : Dot}
    (hx : region 0 (t+3) t 0 x) (left : 0 < x.2) :
    step t (prior x) x := by
  rcases x with ⟨k,j⟩
  simp only [region] at hx
  unfold step prior
  split <;> simp only [region, runs, along]
  all_goals split <;> simp only [Prod.mk.injEq] <;> omega

private theorem balance {t : Int} (lo : 5 ≤ t) (odd : t%2=1) {x : Dot}
    (hx : region 0 (t+3) t 0 x) :
    bit (runs t x) + bit (0 < x.2) = 2 - cost t x := by
  unfold region at hx
  simp only [cost, tips, bit, runs]
  by_cases l : x.2=0
  · rw [ite_eq_right (show x.2≠t-1 by omega), ite_eq_left l,
        ite_eq_left (show x.1%2=0 by omega), ite_eq_right (show ¬ 0<x.2 by omega)]
    split <;> split <;> omega
  rw [ite_eq_right l, ite_eq_left (show 0<x.2 by omega)]
  by_cases r : x.2=t-1
  · rw [ite_eq_left r]
    split <;> split <;> omega
  rw [ite_eq_right r]
  split <;> omega

end Twisted
open Twisted

/-- Toggle the alternating diagonal on an odd strip, moving one terminal
    from the right boundary to a second incidence at the left origin. -/
theorem twist (t : Int) (lo : 5 ≤ t) (odd : t%2=1) :
    Patch (region 0 (t+3) t 0)
      (tips t (fun k => bit (k%2=0 ∧ k≠t-1)) (fun k => bit (k%2=0) + bit (k=0))) := by
  change Patch (region 0 (t+3) t 0) (cost t)
  have valid {x y : Dot} (e : step t x y) :
      region 0 (t+3) t 0 x ∧ region 0 (t+3) t 0 y ∧ ThinWrap.diag x y ∧
      rank t x < rank t y := by
    rcases e with ⟨hx,go,rfl⟩
    obtain ⟨hy,d,_,_,inc⟩ := advance lo odd hx go
    exact ⟨hx,hy,d,inc⟩
  refine ⟨fun x y => step t x y ∨ step t y x, fun _ _ e => e.symm, ?_, ?_, ?_⟩
  · rintro x y (e|e)
    · obtain ⟨a,b,d,_⟩ := valid e
      exact ⟨a,b,d⟩
    obtain ⟨b,a,d,_⟩ := valid e
    exact ⟨a,b,d.flip⟩
  · intro x hx
    have f : Tally (step t x) (bit (runs t x)) :=
      Tally.flag (along x) (fun _ => ⟨fun e => e.2, fun e => ⟨hx,e⟩⟩)
    have b : Tally (fun y => step t y x) (bit (0 < x.2)) := by
      apply Tally.flag (prior x)
      intro y
      constructor
      · rintro ⟨hy,go,eq⟩
        obtain ⟨_,_,p,q,_⟩ := advance lo odd hy go
        rw [eq]
        exact ⟨p,q.symm⟩
      rintro ⟨p,rfl⟩
      exact retreat lo odd hx p
    have sep : ∀ y, step t x y → step t y x → False :=
      fun _ u v => Nat.lt_asymm (valid u).2.2.2 (valid v).2.2.2
    exact (f.add b sep).eqv (fun _ => Iff.rfl) (balance lo odd hx)
  intro P same tip
  have climb : ∀ n : Nat, ∀ x, rank t x < n → region 0 (t+3) t 0 x → P x := by
    intro n
    induction n with
    | zero => intro x h _; omega
    | succ n ih =>
      intro x h hx
      by_cases p : 0 < x.2
      · have e := retreat lo odd hx p
        have lt := (valid e).2.2.2
        exact (same (.inl e)).mp (ih _ (by omega) e.1)
      apply tip x hx
      have d := balance lo odd hx
      unfold bit at d
      rw [ite_eq_right p] at d
      split at d <;> omega
  exact fun x hx => climb _ x (Nat.lt_succ_self _) hx

end Thin.Fold
