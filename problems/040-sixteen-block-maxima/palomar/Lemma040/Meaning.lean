module

public import Lemma040.Route
public import Lemma040.PaidBits
public import Lemma040.Ranks
public import Lemma040.Action6

@[expose] public section

namespace Heavy
open Column Finset
set_option autoImplicit false

theorem unpackAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem unpackOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  simpa only [Bool.or_eq_true] using h

/-- Every price in the integer calculation is the sum on the actual label set.
Both sides of a quote, including the *strict* inequality, are independent of
the existence of any real weighting. -/
structure PriceFacts (F G req exc : List Nat) (q : Quote) (r first : Nat) : Prop where
  len : q.p.length = 16
  positive : 0 < q.d
  strict : 180 * (∑ i ∈ range 16, q.p[i]?.getD 0) + 420 * q.ell < 615 * q.d
  cut : q.cut ≤ q.d
  physical : ∀ x, q.value x = ∑ i ∈ cells x, q.p[i]?.getD 0
  listed : ∀ x ∈ F, q.d ≤ q.value x
  credit : 6 * q.d + loss q.value q.d G + (first + q.reserve r) ≤ (F.map q.value).sum
  paid : ∀ S : Finset Nat, S ⊆ range 16 →
    (∀ a ∈ req, (S ∩ cells a).Nonempty) → (∀ a ∈ exc, S ≠ cells a) →
    (5 ≤ S.card → q.d ≤ (∑ i ∈ S, q.p[i]?.getD 0) + q.ell) ∧
    (S.card = 4 → (∀ a ∈ q.exceptions, S ≠ cells a) → q.cut ≤ ∑ i ∈ S, q.p[i]?.getD 0)
  rank : ∀ x < 2^16, count x = 4 → (∀ a ∈ req, intersects x a) →
    x ∉ exc → x ∉ q.exceptions → q.cut ≤ q.value x

theorem facts (F G req exc : List Nat) (q : Quote) (r first : Nat)
    (ok : quoteOK F G req exc q r first = true) : PriceFacts F G req exc q r first := by
  simp only [quoteOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨len,small⟩,pos⟩,bound⟩,cut⟩,⟨⟨strict,listed⟩,credit⟩⟩,h⟩ := ok
  rw [all_sum _ len] at strict
  have a : q.d - q.ell ≤ half := by omega
  have b : q.cut ≤ half := by omega
  refine ⟨len,pos,strict,cut,cost_sum _ len,listed,credit,?_,?_⟩
  · intro S sub hits allowed
    have hp := paidBits_physical _ _ _ _ _ _ len small a b h S sub hits allowed
    refine ⟨?_,hp.2⟩
    intro size
    have := hp.1 size
    omega
  · intro x hx sz hits allowed
    exact (paidBits_sound _ _ _ _ _ _ len small a b h x hx hits allowed).2 sz

/-- Further fours of a node. Their number and identity are hypotheses, not the
support of an optimizer. Earlier bans apply only to the exact masks. -/
structure Further (F : List Nat) (s : Frame) (xs : List Nat) : Prop where
  unique : xs.Nodup
  slots : xs.length + s.fours.length ≤ 4
  entries : ∀ x ∈ xs, x < 2^16 ∧ count x = 4 ∧ (∀ a ∈ s.need F, intersects x a) ∧ x ∉ s.taken F
  meet : ∀ x ∈ xs, ∀ y ∈ xs, intersects x y

def Covered (F : List Nat) (s : Frame) (q : Quote) (xs : List Nat) : Prop :=
  6 * q.d + loss q.value q.d s.fours + loss q.value q.d xs ≤ (F.map q.value).sum

theorem complete_charge (F : List Nat) (s : Frame) (q : Quote)
    (ok : lastQuote F s q = true) :
    PriceFacts F s.fours (s.need F) (s.taken F) q (4 - s.fours.length) 0 ∧
    ∀ xs, Further F s xs → Covered F s q xs := by
  have hh := facts _ _ _ _ _ _ _ (unpackAnd ok).2
  refine ⟨hh, ?_⟩
  intro xs actual
  have countOK := actual.slots
  have pay : loss q.value q.d xs ≤ q.reserve (4 - s.fours.length) := by
    apply boundLoss _ _ _ _ _ _ actual.unique (by omega)
    intro x mem
    obtain ⟨hx,sz,hits,allowed⟩ := actual.entries x mem
    exact hh.rank x hx sz hits allowed
  have balance := hh.credit
  rw [Nat.zero_add] at balance
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) pay) balance

theorem union_meet (x y : Nat) (J : List Nat) (member : y ∈ J) (hit : intersects x y) :
    intersects x (unionBits J) := by
  obtain ⟨i,hi,hx,hy⟩ := hit
  refine ⟨i,hi,hx,?_⟩
  induction J with
  | nil => contradiction
  | cons z zs ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp member with h | h
    · exact Or.inl (h ▸ hy)
    · exact Or.inr (ih h)

/-- A real member of J is required. The cheapest y need not be present.
In particular this is not a test of hypothetical support containing every member of J. -/
theorem group_charge (F : List Nat) (s : Frame) (J : List Nat) (y : Nat) (q : Quote)
    (ok : groupQuote F s J y q = true) :
    PriceFacts F s.fours (unionBits J :: s.need F) (y :: s.taken F)
      q (3 - s.fours.length) (q.d - q.value y) ∧
    ∀ xs, Further F s xs → (∃ a ∈ xs, a ∈ J) → Covered F s q xs := by
  have qok := unpackAnd ok
  have hh := facts _ _ _ _ _ _ _ qok.2
  refine ⟨hh, ?_⟩
  intro xs actual hit
  have cheap : ∀ a ∈ J, q.value y ≤ q.value a := by
    have z := (unpackAnd qok.1).2
    simpa only [List.all_eq_true,decide_eq_true_eq] using z
  have countOK := actual.slots
  have pay : loss q.value q.d xs ≤
      q.d - q.value y + q.reserve (3 - s.fours.length) := by
    apply boundGroup _ _ _ _ _ _ _ _ actual.unique (by omega) hit cheap
    intro x mem ne
    obtain ⟨hx,sz,hits,allowed⟩ := actual.entries x mem
    apply hh.rank x hx sz
    · obtain ⟨a,ma,ja⟩ := hit
      intro t ht
      rcases List.mem_cons.mp ht with h | h
      · subst t
        exact union_meet x a J ja (actual.meet x mem a ma)
      · exact hits t h
    · intro hb
      exact allowed ((List.mem_cons.mp hb).resolve_left ne)
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) pay) hh.credit

/-- Retain the size of the price minimizer. An exemption for a four
must never silently become an exemption for an underpriced larger mask. -/
structure GroupDetail (F : List Nat) (s : Frame) (J : List Nat) (y : Nat) (q : Quote) : Prop where
  selected : y ∈ J
  size : count y = 4
  all_four : ∀ z ∈ J, count z = 4
  large : ∀ S : Finset Nat, S ⊆ range 16 → 5 ≤ S.card →
    (∀ a ∈ s.need F, (S ∩ cells a).Nonempty) →
    (∃ a ∈ J, (S ∩ cells a).Nonempty) → (∀ a ∈ s.taken F, S ≠ cells a) →
    q.d ≤ (∑ i ∈ S, q.p[i]?.getD 0) + q.ell

theorem group_detail (F : List Nat) (s : Frame) (J : List Nat) (y : Nat) (q : Quote)
    (ok : groupQuote F s J y q = true) : GroupDetail F s J y q := by
  have price := (group_charge _ _ _ _ _ ok).1
  have info := (unpackAnd ok).1
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, fourMask, beq_iff_eq] at info
  obtain ⟨⟨⟨_,h⟩,all⟩,_⟩ := info
  have four : ∀ z ∈ J, count z = 4 := fun z hz => (all z hz).1.2
  refine ⟨h,four y h,four,?_⟩
  intro S sub sz hits witness allowed
  apply (price.paid S sub ?_ ?_).1 sz
  · intro b hb
    rcases List.mem_cons.mp hb with e | e
    · subst b
      obtain ⟨a,ha,hw⟩ := witness
      obtain ⟨x,_,rfl⟩ := represent S sub
      exact (intersects_iff _ _).mp (union_meet x a J ha ((intersects_iff _ _).mpr hw))
    · exact hits b e
  · intro b hb
    rcases List.mem_cons.mp hb with e | e
    · subst b
      intro eq
      rw [eq, ← count_card, four y h] at sz
      omega
    · exact allowed b e

/-- A zero-price proof with unit cutoff forbids even one extra four. -/
theorem no_further (F : List Nat) (s : Frame) (ok : noMore F s = true) :
    ∀ xs, Further F s xs → xs = [] := by
  intro xs actual
  cases xs with
  | nil => rfl
  | cons x xs =>
    have slots := actual.slots
    rw [List.length_cons] at slots
    rcases unpackOr ok with filled | exhausted
    · have := eq_of_beq filled
      omega
    obtain ⟨hx,sz,hits,allowed⟩ := actual.entries x (by simp)
    have pay := (paidBits_sound _ _ (List.replicate 16 0) 0 1 []
      (by decide) (by decide) (by decide) (by decide) exhausted x hx hits allowed).2 sz (by simp)
    rw [cost_sum _ (by decide)] at pay
    have zero : (∑ i ∈ cells x, (List.replicate 16 (0 : Nat))[i]?.getD 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have h := (mem_cells.mp hi).1
      rw [List.getElem?_replicate, ite_eq_left h]
      rfl
    omega

def Copies (p xs ys : List Nat) : Prop :=
  ∀ S : Finset Nat, (∃ z ∈ ys, cells z = S) ↔
    ∃ x ∈ xs, (cells x).image (fun i : Nat => p[i]?.getD 16) = S

theorem copies (p xs ys : List Nat) (vp : validPerm p = true)
    (ok : carries p xs ys = true) : Copies p xs ys := by
  have ab := unpackAnd ok
  intro S
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : z ∈ xs.map (move p) := by
      simpa only [List.contains_iff_mem] using (List.all_eq_true.mp ab.2 z hz)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx,(move_cells vp x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have h : move p x ∈ xs.map (move p) := List.mem_map.mpr ⟨x,hx,rfl⟩
    have hy : move p x ∈ ys := by
      simpa only [List.contains_iff_mem] using (List.all_eq_true.mp ab.1 _ h)
    exact ⟨move p x,hy,move_cells vp x⟩

structure Transport (F : List Nat) (s : Frame) (p src : List Nat) : Prop where
  bijective : Set.BijOn (fun i : Nat => p[i]?.getD 16) (range 16) (range 16)
  fixedF : Copies p F F
  fixedG : Copies p s.fours s.fours
  fixedM : Copies p s.larger s.larger
  earlier : ∀ x ∈ src, x ∈ s.known
  actual : ∀ x ∈ src, move p x < 65536 ∧
    cells (move p x) = (cells x).image (fun i : Nat => p[i]?.getD 16)

theorem transport (F : List Nat) (s : Frame) (p src : List Nat)
    (ok : transfer F s p src = true) : Transport F s p src := by
  simp only [transfer, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨h,a⟩,b⟩,c⟩,⟨⟨_,e⟩,_⟩⟩ := ok
  refine ⟨validPerm_bijOn h,copies _ _ _ h a,copies _ _ _ h b,copies _ _ _ h c,
    ?_, fun x _ => ⟨move_lt h x,move_cells h x⟩⟩
  simpa only [List.all_eq_true,List.contains_iff_mem] using e

theorem exit_copy (F : List Nat) (s : Frame) (k : Kind) (p : List Nat)
    (ok : endCase F s k p = true) :
    Set.BijOn (fun i : Nat => p[i]?.getD 16) (range 16) (range 16) ∧
    Copies p (F ++ s.fours) k.model ∧
    (k ≠ Kind.eight → ∀ xs, Further F s xs → xs = []) := by
  obtain ⟨a,z⟩ := unpackAnd ok
  obtain ⟨vp,h⟩ := unpackAnd a
  refine ⟨validPerm_bijOn vp, copies _ _ _ vp h, ?_⟩
  intro ne
  apply no_further
  cases k <;> first | exact z | exact False.elim (ne rfl)

end Heavy
