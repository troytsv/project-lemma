module

public import Lemma039.RateDrawing

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  {k n s m p : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {δ J : ℝ} {τ : E → E}

omit [DecidableEq E] [Fact p.Prime] in
theorem repaired_score {P : LatinGrid.Layout k n} {R : Rectangle k n}
    (g : Ready E p n s δ) (hk : k ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (pay : (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*J + drawing E k n)
    (good : LatinRepair.Good P R (s^2) (LatinGrid.width (2*Fintype.card E) s)) :
    LatinSelect.score R ≤ J + δ/3 + δ/3 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) g.lower
  have hx := drawing_price g hk hd
  have hy := repair_price hk hn g.pos g.compare hd hd1 g.cheap
  have hq := (Rat.cast_le (K:=ℝ)).mpr ((le_abs_self _).trans good.2.2)
  rw [Rat.cast_sub] at hq
  have hpos : 0 < (n:ℝ)^3 := by positivity
  rw [div_le_iff₀ hpos] at hx hy
  rw [LatinSelect.score,div_le_iff₀ hpos]
  linarith only [hx,hy,hq,pay]

/-- Ordered realizations are repaired without changing the row law, the row and
symbol enumerations, or the bill to which the realization was compared. -/
theorem physical (h : B m < Fintype.card E)
    (g : Ready E p n s δ) (hk : k ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ht : Function.Involutive τ) (z : E → H m) (neg : ∀ a, z (τ a) = -z a)
    (hT : Transversal T) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n)
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P)
    (pay : (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*J + drawing E k n) :
    ∃ R : Rectangle k n, LatinRepair.Good P R (s^2) (LatinGrid.width (2*Fintype.card E) s) ∧
      LatinSelect.score R ≤ J + δ/3 + δ/3 := by
  let q := 2*Fintype.card E
  obtain ⟨hq,hη,gap⟩ := LatinRef.fixed_room E h
  have den : (q:ℝ) * LatinRef.rate m E (1+1/(2*(Fintype.card E:ℝ))) ≤ q-1 := by
    unfold q
    push_cast
    exact gap
  have room : Fintype.card E ^ 2 ≤ 45 * q * s := by
    rw [sq]
    exact Nat.mul_le_mul (show Fintype.card E ≤ 45*q by unfold q; omega) g.room
  have hs := g.pos
  have hk' : k ≤ (s^2)^2 := by rw [← pow_mul]; exact hk.trans g.upper
  obtain ⟨R,good⟩ := LatinRef.repair_with_margin ht g.field z neg hT r c draw P order
    hη.le g.rise den (LatinRef.space_room E h room) hq hs g.fits g.exponential
    (by positivity) hk'
  exact ⟨R,good,repaired_score g hk hd hd1 pay good⟩

end LatinBridge
end
