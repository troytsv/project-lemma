module

public import Lemma039.PairBudget
public import Lemma039.LatinMixture

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]

def root (E : Type*) [Fintype E] : ℝ := (Nat.sqrt (Fintype.card E - 1) : ℝ) + 1
def marginN (E : Type*) [Fintype E] : ℝ := 15 * (Fintype.card E : ℝ)
def lipK (E : Type*) [Fintype E] : ℝ := (Fintype.card E:ℝ) * (8 * root E ^ 3)
def cutoff (E : Type*) [Fintype E] : ℝ := (2 * scale (lipK E) (marginN E))^2
def near (E : Type*) [Fintype E] (p : ℕ) : ℝ := 5 / width p + eps p * scale (lipK E) (marginN E)
def bill (E : Type*) [Fintype E] (p : ℕ) : ℝ := totalPrice (lipK E) (marginN E) * eps p / width p

theorem root_pos (E : Type*) [Fintype E] : 0 < root E := by unfold root; positivity

theorem root_fits (E : Type*) [Fintype E] [Nonempty E] :
    (Fintype.card E : ℝ) ≤ root E^2 := by
  have e : Fintype.card E = Fintype.card E - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos (α := E))).symm
  have n := Nat.succ_le_succ_sqrt' (Fintype.card E - 1)
  unfold root
  conv_lhs => rw [e]
  exact_mod_cast n

theorem margin_pos (E : Type*) [Fintype E] [Nonempty E] : 0 < marginN E :=
  mul_pos (by norm_num) (card_real_pos E)

theorem margin_room (E : Type*) [Fintype E] [Nonempty E] :
    (Fintype.card E:ℝ)*14 < marginN E := by
  unfold marginN
  linarith only [card_real_pos E]

variable [DecidableEq E] {τ : E → E}

/-- Fixed list of inverse maps. Only the common weights will have to be chosen. -/
def maps (p : ℕ) (τ : E → E) (i : E × Bool) (a : E) :=
  quant (fun t => t + eps p * waveSum τ (root E) a t +
    (probe τ (marginN E) i a / width p) * control t)

variable [Nonempty E]

def standard (ht : Function.Involutive τ) : Signal τ :=
  tents ht (root_pos E) (root_fits E)

theorem maps_close (ht : Function.Involutive τ) (hp : cutoff E ≤ width p) (z : E → H m) :
    CloseRanks p z (maps p τ) (near E p) := by
  let f := standard ht
  have n := (margin_pos E).le
  have ok : eps p * scale f.K (marginN E) ≤ 1/2 := ready (K := lipK E) (N := marginN E) hp
  intro i b _ a s _
  have h := balance ht f n ok i
  let x := key z (maps p τ i) b a s
  let u := score (theta b (z a)) s
  have hu : 0 ≤ u ∧ u ≤ 1 := folded_bounds _
  obtain ⟨x0,x1,eq⟩ : 0 ≤ x ∧ x ≤ 1 ∧ profile p f (marginN E) i a x = u :=
    (h.quantile a).inv u hu.1 hu.2
  exact (abs_sub_le _ x _).trans <| add_le_add (mid_key h z b a s)
    (key_delta f n i a x u x0 x1 eq)

omit [NeZero m] in
theorem expansion (ht : Function.Involutive τ) (hp : cutoff E ≤ width p) (z : E → H m)
    (i : E × Bool) (b : H m) (a : E) (s : ZMod p) :
    |mid z (maps p τ i) b a s - (score (theta b (z a)) s -
      eps p * waveSum τ (root E) a (score (theta b (z a)) s))| ≤
        midPrice (lipK E) (marginN E) / width p :=
  midpoint_expansion (standard ht) (margin_pos E).le i
    (balance ht (standard ht) (margin_pos E).le
      (ready (K := lipK E) (N := marginN E) hp) i) z b a s

/-- The same bound on the expected normalized integer positions in a physical row. -/
theorem observed_expansion (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a)
    {T : Finset (ZMod p)} (hT : Transversal T) {j : ZMod p} (hj : j ∈ T)
    (i : E × Bool) (b : H m) (a : E) (x : ZMod p) (hx : x ∈ T) :
    let A := symbols E T
    let k := rowKey z (maps p τ i) (b,j)
    let u := score (theta b (z a)) (j*x)
    |(∑ r ∈ range (tieCount A k (a,x)), (((priorCount A k (a,x)+r : ℕ) : ℝ)+1/2) / A.card) /
      (tieCount A k (a,x) : ℝ) - (u - eps p * waveSum τ (root E) a u)| ≤
        midPrice (lipK E) (marginN E) / width p := by
  have mem : (a,x) ∈ symbols E T := mem_product.mpr ⟨mem_univ _,hx⟩
  have compatible : Compatible τ z (maps p τ i) :=
    choice_sym p ht (standard ht) (marginN E) z neg i
  dsimp only
  rw [← literal_mid T z (maps p τ i) (b,j) (a,x) mem,compatible.row_mid hT hj]
  exact expansion ht hp z i b a (j*x)

theorem main_law (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), ExactWeights μ ∧
      (∀ a, |∑ i, μ.w i * err p z (maps p τ i) a| ≤ 1/(3 * width p^2)) ∧
      ∀ a c, |calibrationError (p := p) τ a c (mixture μ z (maps p τ) a c)| ≤ bill E p := by
  obtain ⟨μ, rat,rest⟩ := simultaneous ht (standard ht) (margin_pos E) (margin_room E).le
    (ready (K := lipK E) (N := marginN E) hp) z neg
  have n : Fraction (marginN E) := Fraction.mul ⟨15,by norm_num⟩ (Fraction.nat _)
  exact ⟨μ,rat n,rest⟩

/-- Closed calibration interface to the earlier finite proof. No discrepancy
    estimate is asserted here. It is precisely the last input still required. -/
theorem phase_bridge (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), ExactWeights μ ∧ ∀ v : ℝ, 0 ≤ v →
      (∀ a c, ∑ r ∈ regular p, |variation (mixture μ z (maps p τ) a c) (z a) (z c) r| ≤
        (regular p).card * v) →
      Estimates p τ z μ (maps p τ) (near E p) (bill E p) v := by
  obtain ⟨μ,rat,_,cal⟩ := main_law ht hp z neg
  have d := wide p
  have e := eps_pos p
  have k : 0 ≤ lipK E := (standard ht).nonneg
  have n := margin_pos E
  have price : 0 ≤ totalPrice (lipK E) (marginN E) := by
    unfold totalPrice crossPrice LatinCalibration.allowance
    positivity
  have budget := scale_nonneg k n.le
  refine ⟨μ,rat,fun v hv changed => ⟨?_,?_,hv,?_,maps_close ht hp z,cal,changed⟩⟩
  · unfold near
    positivity
  · unfold bill
    positivity
  · exact choice_sym p ht (standard ht) (marginN E) z neg

end LatinCalibration
end
