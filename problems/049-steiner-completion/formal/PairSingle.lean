import PairLink

/-!
At t units, lift a specified (t - 1)-unit split through a single free label.
Use two ordinary families E and W. W is the full shadow of the lifted
blocks, with no prior assumption that W is contained in E. Compare their
loads at rank t - 1, then count extensions to get every lower comparison.
-/

namespace SimpleLeave

open Finset

universe u

variable {α : Type u} [DecidableEq α] {V A B I T P : Finset α}
  {E W X : Family α} {k t i : ℕ} {x : α}

private theorem root_load (he : E ⊆ faces V A t) : load E A = E.card := by
  have h : E.filter (fun T => A ⊆ T) = E :=
    filter_eq_self.mpr (fun _ hT => (mem_faces.mp (he hT)).2.1)
  unfold load
  rw [h]

/-- Count completed rows through I by first choosing j more labels. -/
private theorem extension_count (he : E ⊆ faces V A t)
    (hi : I ∈ faces V A i) (it : i ≤ t) (j : ℕ) :
    (∑ J ∈ faces V I j, load E J) = load E I * (t - i).choose j := by
  let Q := E.filter (fun T => I ⊆ T)
  have ci := (mem_faces.mp hi).2.2
  have sub : Q ⊆ faces V I (t - i) := by
    intro T hT
    obtain ⟨h, inc⟩ := mem_filter.mp hT
    obtain ⟨v, _, c⟩ := mem_faces.mp (he h)
    exact mem_faces.mpr ⟨v, inc, by omega⟩
  refine Eq.trans ?_ (count_rows sub j)
  refine sum_congr rfl ?_
  intro J hJ
  have inc := (mem_faces.mp hJ).2.1
  unfold load Q
  apply congrArg Finset.card
  ext T
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1, inc.trans h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A tight comparison at I forces equality on every facet through I. -/
private theorem compare_below (hw : W ⊆ faces V A t) (he : E ⊆ faces V A t)
    (top : ∀ J ∈ faces V A (t - 1), load W J ≤ load E J)
    (hi : I ∈ faces V A i) (it : i < t) :
    load W I ≤ load E I ∧
      (load W I = load E I → ∀ J ∈ faces V A (t - 1), I ⊆ J → load W J = load E J) := by
  obtain ⟨_, ai, ci⟩ := mem_faces.mp hi
  have step : ∀ J ∈ faces V I (t - 1 - i), load W J ≤ load E J := by
    intro J hJ
    obtain ⟨jv, ij, cj⟩ := mem_faces.mp hJ
    exact top J (mem_faces.mpr ⟨jv, ai.trans ij, by omega⟩)
  have w := extension_count hw hi it.le (t - 1 - i)
  have e := extension_count he hi it.le (t - 1 - i)
  constructor
  · have le := sum_le_sum step
    rw [w, e] at le
    exact Nat.le_of_mul_le_mul_right le (Nat.choose_pos (by omega))
  · intro eq J hJ ij
    have sums := w.trans ((congrArg (fun n => n * (t - i).choose (t - 1 - i)) eq).trans e.symm)
    obtain ⟨jv, _, cj⟩ := mem_faces.mp hJ
    exact (sum_eq_sum_iff_of_le step).mp sums J (mem_faces.mpr ⟨jv, ij, by omega⟩)

/-- Two lifted blocks sharing a parent row would also share a row through x. -/
private theorem lifted_shadow (ht : 3 ≤ t) (hk : t < k) (hx : x ∈ V \ A)
    (s : Solves V (insert x A) (k - 1) (t - 1) (t - 1) (star E x) X) :
    (∀ B ∈ X, x ∈ B) ∧ ∃ W, W ⊆ faces V A t ∧
      Solves V A k t (t - 1) W X ∧ (∀ T ∈ W, x ∈ T → T ∈ E) := by
  obtain ⟨xv, xa⟩ := mem_sdiff.mp hx
  have bx : ∀ B ∈ X, x ∈ B := fun _ h =>
    (insert_subset_iff.mp (mem_faces.mp (s.blocks h)).2.1).1
  have blocks : X ⊆ faces V A k := by
    intro B hB
    have h := (next_face xa).mp (s.blocks hB)
    rw [show k - 1 + 1 = k by omega] at h
    exact h.1
  have one : ∀ T ∈ faces V A t, load X T ≤ 1 := by
    intro T hT
    obtain ⟨tv, ain, ct⟩ := mem_faces.mp hT
    have inc : insert x A ⊆ insert x T :=
      insert_subset_iff.mpr ⟨mem_insert_self _ _, ain.trans (subset_insert _ _)⟩
    have size := card_insert_of_notMem xa
    have lo := card_le_card (subset_insert x T)
    have fit : (insert x A).card + (t - 1) ≤ (insert x T).card := by omega
    obtain ⟨J, aj, jt, cj⟩ := exists_subsuperset_card_eq inc (by omega) fit
    have hf : J ∈ faces V (insert x A) (t - 1) :=
      mem_faces.mpr ⟨jt.trans (insert_subset_iff.mpr ⟨xv, tv⟩), aj, cj⟩
    have le : load X T ≤ load X J := by
      unfold load
      apply card_le_card
      intro B hB
      obtain ⟨h, tb⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨h, jt.trans (insert_subset_iff.mpr ⟨bx B h, tb⟩)⟩
    refine le.trans ?_
    rw [s.rows J hf]
    by_cases h : J ∈ star E x <;> simp [h]
  let W := (faces V A t).filter (fun T => 0 < load X T)
  have hw : W ⊆ faces V A t := filter_subset _ _
  have sw : Solves V A k t (t - 1) W X := by
    refine ⟨blocks, s.size, ?_⟩
    intro T hT
    have h₁ := one T hT
    by_cases h : 0 < load X T
    · rw [ite_eq_left (show T ∈ W from mem_filter.mpr ⟨hT, h⟩)]
      omega
    · have no : T ∉ W := fun q => h (mem_filter.mp q).2
      rw [ite_eq_right no]
      omega
  refine ⟨bx, W, hw, sw, ?_⟩
  intro T hT xt
  have f : T ∈ faces V (insert x A) (t - 1) := by
    rw [next_face xa, show t - 1 + 1 = t by omega]
    exact ⟨hw hT, xt⟩
  exact (mem_filter.mp ((s.hit f).mpr ((sw.hit (hw hT)).mp hT))).1

/-- Only top divisibility is needed to dominate all lifted facets.
R may be the original family or the family after removing one shadow. -/
private theorem facet_bound {R : Family α}
    (ht : 3 ≤ t) (hk : t < k) (hx : x ∈ V \ A)
    (hw : W ⊆ faces V A t) (sw : Solves V A k t (t - 1) W X)
    (bx : ∀ B ∈ X, x ∈ B) (keep : ∀ T ∈ W, x ∈ T → T ∈ R)
    (divs : ∀ I ∈ faces V A (t - 1), (k - (t - 1)).choose (t - (t - 1)) ∣ load R I) :
    ∀ I ∈ faces V A (t - 1), load W I ≤ load R I := by
  intro I hi
  by_cases xi : x ∈ I
  · unfold load
    apply card_le_card
    intro T hT
    obtain ⟨w, inc⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨keep T w (inc xi), inc⟩
  obtain ⟨iv, ai, ci⟩ := mem_faces.mp hi
  have row : insert x I ∈ faces V A t := mem_faces.mpr
    ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1, iv⟩, ai.trans (subset_insert _ _),
      by rw [card_insert_of_notMem xi]; omega⟩
  have same : load X I = load X (insert x I) := by
    unfold load
    apply congrArg Finset.card
    ext B
    simp only [mem_filter, insert_subset_iff]
    exact ⟨fun h => ⟨h.1, bx B h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have factor := (PairGlobal.restrict_split sw hw hi (by omega) (by omega)).2
  rw [factor, same, sw.rows _ row]
  by_cases h : insert x I ∈ W
  · rw [ite_eq_left h, Nat.one_mul]
    have pos : 0 < load R I :=
      load_pos.mpr ⟨insert x I, keep _ h (mem_insert_self _ _), subset_insert _ _⟩
    exact Nat.le_of_dvd pos (divs I hi)
  · rw [ite_eq_right h, Nat.zero_mul]
    exact Nat.zero_le _

private theorem point_face (ha : A ⊆ V) (hx : x ∈ V \ A) :
    insert x A ∈ faces V A 1 :=
  mem_faces.mpr ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1, ha⟩, subset_insert _ _,
    card_insert_of_notMem (mem_sdiff.mp hx).2⟩

/-- Positive point differences cost at least a unit. Include A in P but
charge it no units. On the complement of P all point counts agree. -/
private theorem point_budget (ha : A ⊆ V) (ht : 3 ≤ t) (hk : t < k)
    (he : E ⊆ faces V A t) (hw : W ⊆ faces V A t)
    (sw : Solves V A k t (t - 1) W X) (balance : E.card = W.card + k.choose t)
    (points : ∀ I ∈ faces V A 1, (k - 1).choose (t - 1) ∣ load E I)
    (top : ∀ J ∈ faces V A (t - 1), load W J ≤ load E J) :
    ∃ P, A ⊆ P ∧ P ⊆ V ∧ P.card ≤ A.card + k ∧
      ∀ z ∈ V \ P, (star W z).card = (star E z).card := by
  have dom : ∀ z ∈ V \ A, (star W z).card ≤ (star E z).card := by
    intro z hz
    rw [← load_insert hw, ← load_insert he]
    exact (compare_below hw he top (point_face ha hz) (by omega)).1
  let Q := (V \ A).filter (fun z => (star W z).card < (star E z).card)
  have sub : Q ⊆ V \ A := filter_subset _ _
  have charge : ∀ z ∈ V \ A, (star W z).card +
      (if z ∈ Q then (k - 1).choose (t - 1) else 0) ≤ (star E z).card := by
    intro z hz
    by_cases h : z ∈ Q
    · rw [ite_eq_left h]
      have step := (mem_filter.mp h).2
      have hi := point_face ha hz
      have ed := points _ hi
      rw [load_insert he] at ed
      have wc := (PairGlobal.restrict_split sw hw hi (by omega) (by omega)).2
      rw [load_insert hw] at wc
      have wd : (k - 1).choose (t - 1) ∣ (star W z).card :=
        ⟨load X (insert z A), wc.trans (Nat.mul_comm _ _)⟩
      have gain := Nat.le_of_dvd (Nat.sub_pos_of_lt step) (Nat.dvd_sub ed wd)
      omega
    · rw [ite_eq_right h, Nat.add_zero]
      exact dom z hz
  have pay : (∑ z ∈ V \ A, if z ∈ Q then (k - 1).choose (t - 1) else 0) =
      Q.card * (k - 1).choose (t - 1) := by
    have same : (V \ A).filter (fun z => z ∈ Q) = Q := by
      ext z
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
    rw [← sum_filter, same]
    exact sum_const_nat (fun _ _ => rfl)
  have total := sum_le_sum charge
  rw [sum_add_distrib, pay, count_points hw, count_points he, balance, Nat.add_mul] at total
  have bin := Nat.add_one_mul_choose_eq (k - 1) (t - 1)
  rw [show k - 1 + 1 = k by omega, show t - 1 + 1 = t by omega] at bin
  rw [← bin] at total
  have cap : Q.card ≤ k :=
    Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left total) (Nat.choose_pos (by omega))
  have qv : Q ⊆ V := fun _ h => (mem_sdiff.mp (sub h)).1
  refine ⟨A ∪ Q, subset_union_left, union_subset ha qv,
    (card_union_le A Q).trans (Nat.add_le_add (Nat.le_refl _) cap), ?_⟩
  intro z hz
  obtain ⟨v, no⟩ := mem_sdiff.mp hz
  have free : z ∈ V \ A := mem_sdiff.mpr ⟨v, fun h => no (mem_union.mpr (Or.inl h))⟩
  exact Nat.le_antisymm (dom z free)
    (Nat.le_of_not_gt (fun h => no (mem_union.mpr (Or.inr (mem_filter.mpr ⟨free, h⟩)))))

/-- Intersect with T before using force_block. The original lifted
blocks are wider than T, so they cannot be passed to that lemma directly. -/
private theorem from_facets (hw : W ⊆ faces V A t) (sw : Solves V A k t (t - 1) W X)
    (hT : T ∈ faces V A t) (hits : ∀ I ∈ faces T A (t - 1), 0 < load W I) :
    T ∈ W := by
  obtain ⟨_, inc, size⟩ := mem_faces.mp hT
  let Y := X.image (fun B => T ∩ B)
  have full : T ∈ Y := by
    refine force_block (C := Y) inc (A.card + (t - 1)) ?_ (by omega) ?_ ?_
    · have bound : Y.card ≤ X.card := card_image_le
      have n := sw.size
      omega
    · intro R hR
      obtain ⟨B, _, rfl⟩ := mem_image.mp hR
      exact card_le_card inter_subset_left
    · intro I it ai ci
      obtain ⟨U, hu, iu⟩ := load_pos.mp (hits I (mem_faces.mpr ⟨it, ai, ci⟩))
      obtain ⟨B, hb, ub⟩ := (sw.hit (hw hu)).mp hu
      exact ⟨T ∩ B, mem_image.mpr ⟨B, hb, rfl⟩, subset_inter it (iu.trans ub)⟩
  obtain ⟨B, hb, eq⟩ := mem_image.mp full
  have incB : T ∩ B ⊆ B := inter_subset_right
  rw [eq] at incB
  exact (sw.hit hT).mpr ⟨B, hb, incB⟩

/-- A missing row cannot use two labels with zero point difference.
The pair comparison needs 2 < t, even when the anchor is nonempty. -/
private theorem missing_once (ha : A ⊆ V) (ht : 3 ≤ t)
    (he : E ⊆ faces V A t) (hw : W ⊆ faces V A t) (sw : Solves V A k t (t - 1) W X)
    (top : ∀ J ∈ faces V A (t - 1), load W J ≤ load E J)
    (ap : A ⊆ P) (tight : ∀ z ∈ V \ P, (star W z).card = (star E z).card) :
    ∀ T ∈ W \ E, ((V \ P).filter (fun z => z ∈ T)).card ≤ 1 := by
  have free : ∀ z ∈ V \ P, z ∈ V \ A := by
    intro z hz
    obtain ⟨v, n⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨v, fun h => n (ap h)⟩
  have onFace : ∀ J ∈ faces V A (t - 1), ∀ z ∈ V \ P, z ∈ J → load W J = load E J := by
    intro J hj z hz zj
    have eq := tight z hz
    rw [← load_insert hw, ← load_insert he] at eq
    exact (compare_below hw he top (point_face ha (free z hz)) (by omega)).2 eq J hj
      (insert_subset_iff.mpr ⟨zj, (mem_faces.mp hj).2.1⟩)
  intro T hT
  obtain ⟨tw, te⟩ := mem_sdiff.mp hT
  apply card_le_one.mpr
  intro z hz y hy
  obtain ⟨z0, zt⟩ := mem_filter.mp hz
  obtain ⟨y0, yt⟩ := mem_filter.mp hy
  by_contra ne
  let I := insert z (insert y A)
  have it : I ⊆ T := insert_subset_iff.mpr
    ⟨zt, insert_subset_iff.mpr ⟨yt, (mem_faces.mp (hw tw)).2.1⟩⟩
  have ya := (mem_sdiff.mp (free y y0)).2
  have za := (mem_sdiff.mp (free z z0)).2
  have nz : z ∉ insert y A := fun h => (mem_insert.mp h).elim ne za
  have hi : I ∈ faces V A 2 := by
    refine mem_faces.mpr ⟨it.trans (mem_faces.mp (hw tw)).1,
      (subset_insert y A).trans (subset_insert z (insert y A)), ?_⟩
    unfold I
    rw [card_insert_of_notMem nz, card_insert_of_notMem ya]
  have small := (compare_below hw he top hi (by omega)).1
  have sub : E.filter (fun R => I ⊆ R) ⊆ W.filter (fun R => I ⊆ R) := by
    intro R hR
    obtain ⟨re, ir⟩ := mem_filter.mp hR
    obtain ⟨zr, rest⟩ := insert_subset_iff.mp ir
    have yr := (insert_subset_iff.mp rest).1
    refine mem_filter.mpr ⟨from_facets hw sw (he re) ?_, ir⟩
    intro J hj
    obtain ⟨jr, _, cj⟩ := mem_faces.mp hj
    have f := faces_mono (mem_faces.mp (he re)).1 hj
    have pos : 0 < load E J := load_pos.mpr ⟨R, re, jr⟩
    by_cases zj : z ∈ J
    · rw [onFace J f z z0 zj]
      exact pos
    by_cases yj : y ∈ J
    · rw [onFace J f y y0 yj]
      exact pos
    have miss : z ∉ insert y J := fun h => (mem_insert.mp h).elim ne zj
    have le : (insert z (insert y J)).card ≤ R.card :=
      card_le_card (insert_subset_iff.mpr ⟨zr, insert_subset_iff.mpr ⟨yr, jr⟩⟩)
    rw [card_insert_of_notMem miss, card_insert_of_notMem yj] at le
    have cr := (mem_faces.mp (he re)).2.2
    omega
  have eq := eq_of_subset_of_card_le sub small
  have hit : T ∈ W.filter (fun R => I ⊆ R) := mem_filter.mpr ⟨tw, it⟩
  rw [← eq] at hit
  exact te (mem_filter.mp hit).1

private theorem filter_difference (E W : Family α) (p : Finset α → Prop) [DecidablePred p] :
    (E \ W).filter p = E.filter p \ W.filter p := by
  ext T
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun q => h.1.2 q.1⟩,
    fun h => ⟨⟨h.1.1, fun q => h.2 ⟨q, h.1.2⟩⟩, h.1.2⟩⟩

/-- Rows of E outside P that are absent from W cost at least one
incidence each. A row of W absent from E pays at most one. -/
private theorem inside_bound (he : E ⊆ faces V A t)
    (tight : ∀ z ∈ V \ P, (star W z).card = (star E z).card)
    (once : ∀ T ∈ W \ E, ((V \ P).filter (fun z => z ∈ T)).card ≤ 1) :
    (E \ W).card ≤ ((E \ W).filter (fun T => T ⊆ P)).card + (W \ E).card := by
  have equal : ∀ z ∈ V \ P, (star (E \ W) z).card = (star (W \ E) z).card := by
    intro z hz
    have h₁ := card_sdiff_add_card (star E z) (star W z)
    have h₂ := card_sdiff_add_card (star W z) (star E z)
    rw [union_comm] at h₂
    have count := tight z hz
    have diff : ∀ F G : Family α, star (F \ G) z = star F z \ star G z :=
      fun F G => filter_difference F G (fun T => z ∈ T)
    rw [diff, diff]
    omega
  have pay : ((V \ P).biUnion (star (E \ W))).card ≤ (W \ E).card := by
    calc
      _ ≤ ∑ z ∈ V \ P, (star (E \ W) z).card := card_biUnion_le
      _ = ∑ z ∈ V \ P, (star (W \ E) z).card := sum_congr rfl equal
      _ = ∑ T ∈ W \ E, ((V \ P).filter (fun z => z ∈ T)).card := by
        simp only [star, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ ∑ _T ∈ W \ E, (1 : ℕ) := sum_le_sum once
      _ = (W \ E).card := (card_eq_sum_ones _).symm
  let R := (E \ W).filter (fun T => T ⊆ P)
  have cover : E \ W ⊆ R ∪ (V \ P).biUnion (star (E \ W)) := by
    intro T hT
    by_cases h : T ⊆ P
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hT, h⟩))
    obtain ⟨z, zt, zp⟩ := Finset.not_subset.mp h
    have zv := (mem_faces.mp (he (mem_sdiff.mp hT).1)).1 zt
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨z, mem_sdiff.mpr ⟨zv, zp⟩, mem_filter.mpr ⟨hT, zt⟩⟩))
  exact (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add (Nat.le_refl _) pay))

/-- The rows in P saturate even a k-label extension of P. In particular,
the entire new shadow lies in E and is disjoint from the lifted shadow. -/
private theorem find_block (he : E ⊆ faces V A t) (balance : E.card = W.card + k.choose t)
    (room : A.card + k ≤ V.card) (ap : A ⊆ P) (pv : P ⊆ V) (cap : P.card ≤ A.card + k)
    (tight : ∀ z ∈ V \ P, (star W z).card = (star E z).card)
    (once : ∀ T ∈ W \ E, ((V \ P).filter (fun z => z ∈ T)).card ≤ 1) :
    ∃ B ∈ faces V A k, faces B A t ⊆ E \ W := by
  obtain ⟨B, pb, bv, cb⟩ := exists_subsuperset_card_eq pv cap room
  have ab := ap.trans pb
  let R := (E \ W).filter (fun T => T ⊆ P)
  have sub : R ⊆ faces B A t := by
    intro T hT
    obtain ⟨h, tp⟩ := mem_filter.mp hT
    exact mem_faces.mpr ⟨tp.trans pb, (mem_faces.mp (he (mem_sdiff.mp h).1)).2⟩
  have enough : (faces B A t).card ≤ R.card := by
    rw [card_faces ab, cb, Nat.add_sub_cancel_left]
    have bound := inside_bound he tight once
    have h₁ := card_sdiff_add_card E W
    have h₂ := card_sdiff_add_card W E
    rw [union_comm] at h₂
    unfold R
    omega
  refine ⟨B, mem_faces.mpr ⟨bv, ab, cb⟩, ?_⟩
  rw [← eq_of_subset_of_card_le sub enough]
  exact filter_subset _ _

/-- Subtract one genuine block, preserving divisibility at the facets. -/
theorem subtract_shadow (hk : t < k) (hb : B ∈ faces V A k)
    (sub : faces B A t ⊆ E)
    (divs : ∀ I ∈ faces V A (t - 1), (k - (t - 1)).choose (t - (t - 1)) ∣ load E I) :
    ∀ I ∈ faces V A (t - 1), (k - (t - 1)).choose (t - (t - 1)) ∣ load (E \ faces B A t) I := by
  have rows : faces B A t ⊆ faces V A t := faces_mono (mem_faces.mp hb).1
  have sol : Solves V A k t 1 (faces B A t) {B} := by
    refine ⟨singleton_subset_iff.mpr hb, card_singleton _, ?_⟩
    intro T hT
    have iffB : T ∈ faces B A t ↔ T ⊆ B :=
      ⟨fun h => (mem_faces.mp h).1, fun h => mem_faces.mpr ⟨h, (mem_faces.mp hT).2⟩⟩
    unfold load
    rw [filter_singleton]
    by_cases h : T ⊆ B
    · rw [ite_eq_left h, ite_eq_left (iffB.mpr h), card_singleton]
    · rw [ite_eq_right h, ite_eq_right (mt iffB.mp h), card_empty]
  intro I hi
  have n := (PairGlobal.restrict_split sol rows hi (by omega) (by omega)).2
  have d : (k - (t - 1)).choose (t - (t - 1)) ∣ load (faces B A t) I :=
    ⟨load {B} I, n.trans (Nat.mul_comm _ _)⟩
  have incl : (faces B A t).filter (fun T => I ⊆ T) ⊆ E.filter (fun T => I ⊆ T) := by
    intro T hT
    obtain ⟨h, it⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨sub h, it⟩
  unfold load
  rw [filter_difference, card_sdiff_of_subset incl]
  exact Nat.dvd_sub (divs I hi) d

/-- Once the new shadow is removed, the same facet inequality is
tight at the root. It is therefore tight on every facet. -/
private theorem finish_lift (ha : A ⊆ V) (ht : 3 ≤ t) (hk : t < k) (hx : x ∈ V \ A)
    (he : E ⊆ faces V A t) (mass : E.card = t * k.choose t)
    (divs : ∀ I ∈ faces V A (t - 1), (k - (t - 1)).choose (t - (t - 1)) ∣ load E I)
    (s : Solves V (insert x A) (k - 1) (t - 1) (t - 1) (star E x) X)
    (hw : W ⊆ faces V A t) (sw : Solves V A k t (t - 1) W X)
    (balance : E.card = W.card + k.choose t)
    (bx : ∀ D ∈ X, x ∈ D) (keep : ∀ T ∈ W, x ∈ T → T ∈ E)
    (hb : B ∈ faces V A k) (fresh : faces B A t ⊆ E \ W) :
    x ∉ B ∧ Solves V A k t t E (insert B X) := by
  obtain ⟨bv, ab, cb⟩ := mem_faces.mp hb
  have xa := (mem_sdiff.mp hx).2
  have nx : x ∉ B := by
    intro xb
    have inc : insert x A ⊆ B := insert_subset_iff.mpr ⟨xb, ab⟩
    have size := card_insert_of_notMem xa
    obtain ⟨T, it, tb, ct⟩ := exists_subsuperset_card_eq inc
      (show (insert x A).card ≤ A.card + t by omega) (by omega)
    obtain ⟨xt, ain⟩ := insert_subset_iff.mp it
    have f : T ∈ faces B A t := mem_faces.mpr ⟨tb, ain, ct⟩
    have row : T ∈ faces V (insert x A) (t - 1) :=
      mem_faces.mpr ⟨tb.trans bv, it, by omega⟩
    obtain ⟨te, tw⟩ := mem_sdiff.mp (fresh f)
    exact tw ((sw.hit (faces_mono bv f)).mpr ((s.hit row).mp (mem_filter.mpr ⟨te, xt⟩)))
  have sub : faces B A t ⊆ E := fun _ h => (mem_sdiff.mp (fresh h)).1
  let R := E \ faces B A t
  have hr : R ⊆ faces V A t := fun _ h => he (mem_sdiff.mp h).1
  have keepR : ∀ T ∈ W, x ∈ T → T ∈ R := by
    intro T tw xt
    exact mem_sdiff.mpr ⟨keep T tw xt, fun h => (mem_sdiff.mp (fresh h)).2 tw⟩
  have top := facet_bound ht hk hx hw sw bx keepR (subtract_shadow hk hb sub divs)
  have count : R.card = W.card := by
    unfold R
    rw [card_sdiff_of_subset sub, card_faces ab, cb, Nat.add_sub_cancel_left,
      balance, Nat.add_sub_cancel]
  have root : A ∈ faces V A 0 := mem_faces.mpr ⟨ha, Subset.rfl, by omega⟩
  have eq : load W A = load R A := by rw [root_load hw, root_load hr, count]
  have same := (compare_below hw hr top root (by omega)).2 eq
  have rem : R ⊆ W := by
    intro T tr
    refine from_facets hw sw (hr tr) ?_
    intro I hi
    have f := faces_mono (mem_faces.mp (hr tr)).1 hi
    obtain ⟨it, ai, _⟩ := mem_faces.mp hi
    rw [same I f ai]
    exact load_pos.mpr ⟨T, tr, it⟩
  refine ⟨nx, exact_rows (C := insert B X) (insert_subset_iff.mpr ⟨hb, sw.blocks⟩)
    ?_ he mass ?_⟩
  · have nb : B ∉ X := fun h => nx (bx B h)
    rw [card_insert_of_notMem nb, sw.size]
    omega
  · intro T te
    by_cases tb : T ⊆ B
    · exact ⟨B, mem_insert_self _ _, tb⟩
    have tr : T ∈ R := mem_sdiff.mpr ⟨te, fun h => tb (mem_faces.mp h).1⟩
    obtain ⟨D, hd, td⟩ := (sw.hit (he te)).mp (rem tr)
    exact ⟨D, mem_insert_of_mem hd, td⟩

/-- A specified split at one free point, of size t - 1, extends by
exactly one block avoiding that point. Only the point and facet divisors
are needed at this step. All sets still include the original anchor A. -/
theorem single_lift (ha : A ⊆ V) (ht : 3 ≤ t) (hk : t < k)
    (he : E ⊆ faces V A t) (mass : E.card = t * k.choose t)
    (points : ∀ I ∈ faces V A 1, (k - 1).choose (t - 1) ∣ load E I)
    (facets : ∀ I ∈ faces V A (t - 1), (k - (t - 1)).choose (t - (t - 1)) ∣ load E I)
    (hx : x ∈ V \ A)
    (s : Solves V (insert x A) (k - 1) (t - 1) (t - 1) (star E x) X) :
    ∃ B ∈ faces V A k, x ∉ B ∧ Solves V A k t t E (insert B X) := by
  obtain ⟨bx, W, hw, sw, keep⟩ := lifted_shadow ht hk hx s
  have root : A ∈ faces V A 0 := mem_faces.mpr ⟨ha, Subset.rfl, by omega⟩
  have count : W.card = (t - 1) * k.choose t := by
    have countAll := (PairGlobal.restrict_split sw hw root (by omega) (by omega)).2
    rw [root_load hw, root_load sw.blocks, sw.size] at countAll
    exact countAll
  have balance : E.card = W.card + k.choose t := by
    rw [mass, count, ← Nat.succ_mul, show (t - 1).succ = t by omega]
  have top := facet_bound ht hk hx hw sw bx keep facets
  obtain ⟨P, ap, pv, cap, tight⟩ := point_budget ha ht hk he hw sw balance points top
  have once := missing_once ha ht he hw sw top ap tight
  have room : A.card + k ≤ V.card := by
    obtain ⟨D, hD⟩ := card_pos.mp (show 0 < X.card by rw [sw.size]; omega)
    obtain ⟨dv, _, cd⟩ := mem_faces.mp (sw.blocks hD)
    rw [← cd]
    exact card_le_card dv
  obtain ⟨B, hb, fresh⟩ := find_block he balance room ap pv cap tight once
  exact ⟨B, hb, finish_lift ha ht hk hx he mass facets s hw sw balance bx keep hb fresh⟩

/-- In the all-ranks setting one may choose any single point of
degree t - 1 in block units. Its split decides the whole instance. -/
theorem single_descent (ha : A ⊆ V) (ht : 3 ≤ t) (hk : t < k)
    (he : E ⊆ faces V A t) (mass : E.card = t * k.choose t)
    (checks : Checks V A k t (t - 1) E)
    (hx : x ∈ V \ A) (degree : (star E x).card = (t - 1) * (k - 1).choose (t - 1)) :
    (∃! C, Solves V A k t t E C) ↔
      ∃! X, Solves V (insert x A) (k - 1) (t - 1) (t - 1) (star E x) X := by
  constructor
  · rintro ⟨C, s, _⟩
    obtain ⟨link, count⟩ :=
      PairGlobal.restrict_split s he (point_face ha hx) (by omega) (by omega)
    rw [load_insert he, degree] at count
    have size : load C (insert x A) = t - 1 :=
      Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (show t - 1 ≤ k - 1 by omega)) count.symm
    have same : E.filter (fun T => insert x A ⊆ T) = star E x := by
      ext T
      simp only [star, mem_filter, insert_subset_iff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (mem_faces.mp (he h.1)).2.1⟩⟩
    rw [size, same] at link
    exact ⟨_, link, fun _ h => unique (show t - 1 ≤ k - 1 by omega) (le_refl (t - 1)) h link⟩
  · rintro ⟨X, s, _⟩
    obtain ⟨B, _, _, sol⟩ := single_lift ha ht hk he mass
      (checks 1 (by omega) (by omega)) (checks (t - 1) (by omega) (le_refl _)) hx s
    exact ⟨insert B X, sol, fun _ h => unique hk.le (le_refl t) h sol⟩

end SimpleLeave
