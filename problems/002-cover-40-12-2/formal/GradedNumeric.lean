import GradedInitial

namespace CoverForty.GradedPrice
open Finset Incidence PriceCertificate BranchPrice

deriving instance DecidableEq for State

def bitUse (m : ℕ) (i : Block) : ℕ := (m.testBit i.val).toNat

def maskRank (m : ℕ) : ℕ := ((List.finRange 15).map (bitUse m)).sum

def maskExtra (m t : ℕ) : ℕ := maskRank (m &&& t) - 1

theorem bitUse_eq (m : ℕ) (i : Block) : bitUse m i = coordUse (maskRow m) i := by
  cases h : m.testBit i.val <;> simp [bitUse,coordUse,h]

theorem maskRank_eq (m : ℕ) : maskRank m = (maskRow m).card := by
  unfold maskRank
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [bitUse_eq]
  simp [coordUse,maskRow]

theorem maskExtra_eq (m t : ℕ) : maskExtra m t = extraUse (maskRow m) (maskRow t) := by
  simp [maskExtra,maskRank_eq,maskRow_and,extraUse]

def rawFits (s : State) (m : ℕ) : Prop :=
  (∀ i : Block, (s.fixed.map fun t => bitUse t i).sum + bitUse m i ≤ 12) ∧
  (∀ j : Fin s.axes.length,
    (s.fixed.map fun t => maskExtra t (s.axes.get j)).sum + maskExtra m (s.axes.get j) ≤ 8)

instance (s : State) (m : ℕ) : Decidable (rawFits s m) := by
  unfold rawFits
  infer_instance

theorem rawFits_eq (s : State) (m : ℕ) : rawFits s m ↔ s.Fits (maskRow m) := by
  simp only [rawFits,State.Fits,State.fixedCost,State.axis,bitUse_eq,maskExtra_eq]

def rawLow (s : State) (m : ℕ) : Prop :=
  (s.fixed.map fun t => maskExtra t m).sum ≤ 5 ∧ rawFits s m

instance (s : State) (m : ℕ) : Decidable (rawLow s m) := by unfold rawLow; infer_instance

theorem rawLow_eq (s : State) (m : ℕ) :
    rawLow s m ↔ s.Fits (maskRow m) ∧ s.fixedCost (fun T => extraUse T (maskRow m)) ≤ 5 := by
  simp [rawLow,State.fixedCost,maskExtra_eq,rawFits_eq,and_comm]

def rawBill (p : Dual) (s : State) (m : ℕ) : ℕ :=
  ((List.finRange 15).map (fun i => p.cp i * bitUse m i)).sum +
    ((List.finRange s.axes.length).map fun j => p.ep j * maskExtra m (s.axes.get j)).sum +
    p.rankPrice * (maskRank m - 4)

theorem rawBill_eq (p : Dual) (s : State) (m : ℕ) : rawBill p s m = p.bill s (maskRow m) := by
  simp only [rawBill,Dual.bill,gradedCost,priceCost,State.axis,← List.ofFn_eq_map,
    List.sum_ofFn,bitUse_eq,maskExtra_eq,maskRank_eq]

def rawHigh (s : State) (p : Dual) : ℕ → ℕ → Bool
  | 0, m => decide (p.unit ≤ rawBill p s m ∨ ¬ rawFits s m)
  | n+1, m => if p.unit ≤ rawBill p s m ∨ ¬ rawFits s m then true
    else if 5 ≤ maskRank m then false
    else (List.finRange 15).all (fun i =>
      if m.testBit i.val then true else rawHigh s p n (m ||| 2^i.val))

set_option maxHeartbeats 1000000 in
theorem rawHigh_sound {s : State} {p : Dual} {n m : ℕ} {T : Finset Block}
    (fits : s.Fits T) (rank5 : 5 ≤ T.card) (sub : maskRow m ⊆ T)
    (valid : rawHigh s p n m = true) : p.unit ≤ p.bill s T := by
  have pay {m' : ℕ} (incl : maskRow m' ⊆ T)
      (stop : p.unit ≤ rawBill p s m' ∨ ¬rawFits s m') : p.unit ≤ p.bill s T := by
    rcases stop with enough | bad
    · rw [rawBill_eq] at enough
      exact enough.trans (gradedCost_mono s.axis p.cp p.ep p.rankPrice incl)
    · exact False.elim (bad ((rawFits_eq s m').mpr (fits.mono incl)))
  induction n generalizing m with
  | zero => exact pay sub (of_decide_eq_true valid)
  | succ n ih =>
    by_cases stop : p.unit ≤ rawBill p s m ∨ ¬rawFits s m
    · exact pay sub stop
    · by_cases large : 5 ≤ maskRank m
      · have impossible : false = true := by
          simpa only [rawHigh,ite_eq_right stop,ite_eq_left large] using valid
        exact Bool.noConfusion impossible
      · have small : (maskRow m).card < 5 := by rw [← maskRank_eq]; omega
        obtain ⟨i,hi,notMem⟩ := exists_mem_notMem_of_card_lt_card
          (show (maskRow m).card < T.card by omega)
        have normalized :
            (List.finRange 15).all (fun i => if m.testBit i.val then true
              else rawHigh s p n (m ||| 2^i.val)) = true := by
          simpa only [rawHigh,ite_eq_right stop,ite_eq_right large] using valid
        have extra := List.all_eq_true.mp normalized i (List.mem_finRange _)
        have notBit : ¬(m.testBit i.val = true) := fun h => notMem ((mem_maskRow m i).mpr h)
        rw [ite_eq_right notBit] at extra
        have expanded : maskRow (m ||| 2^i.val) ⊆ T := by
          rw [maskRow_add_bit]
          exact insert_subset hi sub
        exact ih expanded extra

private theorem sum_toFinset_map_le {α : Type*} [DecidableEq α]
    (xs : List α) (f : α → ℕ) :
    (∑ x ∈ xs.toFinset, f x) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : x ∈ xs.toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      omega

def rawLows (s : State) : List ℕ := s.lows.filter (fun m => decide (rawLow s m))

private theorem low_image (s : State) : ((rawLows s).map maskRow).toFinset = s.lowCandidates := by
  ext R
  simp [rawLows,State.lowCandidates,rawLow_eq]
  constructor
  · rintro ⟨m,⟨hm,fit,rest⟩,rfl⟩
    exact ⟨⟨m,hm,rfl⟩,fit,rest⟩
  · rintro ⟨⟨m,hm,rfl⟩,fit,rest⟩
    exact ⟨m,⟨hm,fit,rest⟩,rfl⟩

def rawDeficit (s : State) (p : Dual) (m : ℕ) : ℕ :=
  let deficit := p.unit - rawBill p s m
  if 0 < deficit then (if rawLow s m then deficit else 0) else 0

private theorem rawDeficit_bound (s : State) (p : Dual) :
    (∑ R ∈ s.lowCandidates, (p.unit - p.bill s R)) ≤ (s.lows.map (rawDeficit s p)).sum := by
  rw [← low_image]
  refine (sum_toFinset_map_le _ (fun R => p.unit - p.bill s R)).trans ?_
  rw [List.map_map]
  change ((rawLows s).map fun m => p.unit - p.bill s (maskRow m)).sum ≤ _
  unfold rawLows
  induction s.lows with
  | nil => simp
  | cons m ms ih =>
    by_cases h : rawLow s m
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left h,
        List.map_cons,List.sum_cons,rawDeficit,rawBill_eq]
      have e : (if 0 < p.unit - p.bill s (maskRow m) then p.unit - p.bill s (maskRow m)
          else 0) = p.unit - p.bill s (maskRow m) := by split <;> omega
      rw [e]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right h,
        List.map_cons,List.sum_cons,rawDeficit,ite_self,zero_add]
      exact ih

def checkRawLeaf (s : State) : Leaf → Prop
  | .few => (rawLows s).length + 20 < 40 - s.fixed.length
  | .dual p =>
    p.remaining s + (s.lows.map (rawDeficit s p)).sum < (40 - s.fixed.length) * p.unit ∧
      ∀ m ∈ s.transversals, rawHigh s p 5 m = true

instance (s : State) (l : Leaf) : Decidable (checkRawLeaf s l) := by
  rcases l with _ | p <;> unfold checkRawLeaf <;> infer_instance

theorem checkRawLeaf_sound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (s : State) (l : Leaf) (r : s.Realized B)
    (valid : checkRawLeaf s l) : False := by
  classical
  let S : Finset Point := univ \ r.placed.toFinset
  have count : S.card = 40 - s.fixed.length := by
    have sizes := congrArg List.length r.placement
    simp only [List.length_map] at sizes
    simp [S,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup r.distinct,sizes]
  have outside (x : Point) (hx : x ∈ S) : x ∉ r.placed := by
    simpa using (mem_sdiff.mp hx).2
  have unique : Set.InjOn (row B) {x | x ∈ S ∧ rank B x = 4} := fun x hx y hy eq =>
    r.distinctLow ⟨outside x hx.1,hx.2⟩ ⟨outside y hy.1,hy.2⟩ eq
  have low (x : Point) (hx : x ∈ S) (lo : rank B x = 4) : row B x ∈ s.lowCandidates :=
    physical_low r cap cov (outside x hx) lo
  rcases l with _ | p
  · have small : s.lowCandidates.card ≤ (rawLows s).length := by
      calc
        s.lowCandidates.card = ((rawLows s).map maskRow).toFinset.card := by rw [low_image]
        _ ≤ ((rawLows s).map maskRow).length := List.toFinset_card_le _
        _ = (rawLows s).length := List.length_map _
    apply graded_few_contradiction cap cov S unique s.lowCandidates low
    rw [count]
    unfold checkRawLeaf at valid
    omega
  · obtain ⟨shortfall,hi⟩ := valid
    have high (x : Point) (hx : x ∈ S) (big : 4 < rank B x) : p.unit ≤ p.bill s (row B x) := by
      obtain ⟨m,hm,sub⟩ := r.highComplete x (outside x hx) big
      exact rawHigh_sound (physical_fit r cap cov (outside x hx)) big sub (hi m hm)
    apply graded_leaf_contradiction S (fun x _ => min_rank cap cov x)
      unique s.lowCandidates (p.bill s) p.unit (p.remaining s) low high (physical_remaining r cap cov p)
    have le := rawDeficit_bound s p
    rw [count]
    omega

def checkRawTree : State → CaseTree Leaf → Prop := CaseTree.Valid checkRawLeaf

private def decideRawTree (s : State) (t : CaseTree Leaf) : Decidable (checkRawTree s t) :=
  match t with
  | .leaf l => inferInstanceAs (Decidable (checkRawLeaf s l))
  | .low m l r =>
    letI := decideRawTree (s.present m) l
    letI := decideRawTree (s.absent m) r
    inferInstanceAs (Decidable ((maskRow m).card = 4 ∧ checkRawTree (s.present m) l ∧
      checkRawTree (s.absent m) r))

instance (s : State) (t : CaseTree Leaf) : Decidable (checkRawTree s t) := decideRawTree s t

theorem exclude_graded_raw {B : Blocks} {d : ℕ}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (core : Fin d → ℕ) (coreInjective : Function.Injective (fun j => maskRow (core j)))
    (size : ∀ j, (maskRow (core j)).card = 4) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (core j))
    (exactCount : (ElevenCore.doubledTypes B).card = d)
    (tree : CaseTree Leaf) (valid : checkRawTree (State.initial core) tree) : False :=
  CaseTree.sound cov checkRawLeaf (checkRawLeaf_sound cap cov) tree _ valid
    (realize_initial cap cov core coreInjective size slots realizes exactCount)

#print axioms exclude_graded_raw
end CoverForty.GradedPrice
