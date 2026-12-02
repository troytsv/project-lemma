import HalvingMasks

namespace Design16.Halving
open Finset

def translate (t p : Point) : Point := Fin.ofNat 16 (p.val ^^^ t.val)

def generator (i : Fin 4) : Point := Fin.ofNat 16 (2^i.val)

def Invariant (H : Family) : Prop :=
  ∀ B ∈ H, B.image turn ∈ H ∧ ∀ i : Fin 4, B.image (translate (generator i)) ∈ H

private def step (t : Point) (i : Fin 4) (p : Point) : Point :=
  if t.val.testBit i.val then translate (generator i) p else p

private theorem translation_bits : ∀ t p : Point,
    translate t p = step t 3 (step t 2 (step t 1 (step t 0 p))) := by decide +kernel

theorem invariant_image {H : Family} (h : Invariant H) (jt : Fin 5 × Point)
    {B : Block} (hb : B ∈ H) : B.image (pointImage jt) ∈ H := by
  have hturn : ∀ j : Nat, ∀ B ∈ H, B.image (turn^[j]) ∈ H := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro B hb
      simpa [Function.iterate_succ,Finset.image_image] using ih (B.image turn) (h B hb).1
  have hstep (t : Point) (i : Fin 4) (B : Block) (hb : B ∈ H) : B.image (step t i) ∈ H := by
    unfold step
    by_cases ht : t.val.testBit i.val = true
    · simpa [ht] using (h B hb).2 i
    · simpa [ht] using hb
  have hshift (t : Point) (B : Block) (hb : B ∈ H) : B.image (translate t) ∈ H := by
    have inner := hstep t 3 _ (hstep t 2 _ (hstep t 1 _ (hstep t 0 _ hb)))
    have e : translate t = step t 3 ∘ step t 2 ∘ step t 1 ∘ step t 0 := funext (translation_bits t)
    simpa [e,image_image,Function.comp_assoc] using inner
  change B.image (translate jt.2 ∘ (turn^[jt.1.val])) ∈ H
  rw [← image_image]
  exact hshift jt.2 _ (hturn jt.1.val B hb)

def inverseTag (jt : Fin 5 × Point) : Fin 5 × Point :=
  let j : Fin 5 := Fin.ofNat 5 (5-jt.1.val)
  (j,(turn^[j.val]) jt.2)

private theorem inversePoint : ∀ (jt : Fin 5 × Point) (p : Point),
    pointImage (inverseTag jt) (pointImage jt p) = p := by decide +kernel

theorem pointImage_inj (jt : Fin 5 × Point) : Function.Injective (pointImage jt) :=
  fun a b h => (inversePoint jt a).symm.trans ((congrArg (pointImage (inverseTag jt)) h).trans (inversePoint jt b))

theorem orbit_full_of_mem {H : Family} (h : Invariant H) {A B : Block}
    (ha : A ∈ orbit B) (hh : A ∈ H) : orbit B ⊆ H := by
  obtain ⟨jt,_,rfl⟩ := mem_image.mp ha
  have recovered : (B.image (pointImage jt)).image (pointImage (inverseTag jt)) = B := by
    rw [image_image,show pointImage (inverseTag jt) ∘ pointImage jt = id from funext (inversePoint jt)]
    simp
  have hB : B ∈ H := recovered ▸ invariant_image h (inverseTag jt) hh
  intro A ha
  obtain ⟨jt,_,rfl⟩ := mem_image.mp ha
  exact invariant_image h jt hB

structure OrbitRow where
  seed : Mask
  moved : List Mask
  code : Nat

def rowOrbit (r : OrbitRow) : Family := orbit (ofMask r.seed.val)

def contained (t b : Mask) : Bool := t.val &&& b.val == t.val

def codeOf (tests : List Mask) (values : Mask → Nat) : Nat :=
  tests.foldr (fun t acc => values t + 21 * acc) 0

def rowCount (r : OrbitRow) (t : Mask) : Nat := (r.moved.filter (contained t)).length

def ValidRow (tests : List Mask) (r : OrbitRow) : Prop :=
  (ofMask r.seed.val).card = 7 ∧ r.moved.length = 80 ∧
  (∀ jt : Fin 5 × Point, rawMove jt r.seed.val = (r.moved[moveIndex jt]!).val) ∧
  r.code = codeOf tests (rowCount r)

private theorem index_lt (jt : Fin 5 × Point) : moveIndex jt < 80 := by
  unfold moveIndex
  have := jt.1.isLt
  have := jt.2.isLt
  omega

private theorem existsIndex (i : Nat) (hi : i < 80) : ∃ jt : Fin 5 × Point, moveIndex jt = i := by
  refine ⟨(⟨i/16,by omega⟩,⟨i%16,by omega⟩), ?_⟩
  change i / 16 * 16 + i % 16 = i
  omega

theorem realizes {tests : List Mask} {r : OrbitRow} (hr : ValidRow tests r) :
    rowOrbit r = decode r.moved.toFinset := by
  ext B
  constructor
  · intro h
    obtain ⟨jt,_,rfl⟩ := mem_image.mp h
    have hi : moveIndex jt < r.moved.length := hr.2.1 ▸ index_lt jt
    have hh := hr.2.2.1 jt
    rw [getElem!_pos r.moved _ hi] at hh
    apply mem_image.mpr
    refine ⟨r.moved[moveIndex jt], List.mem_toFinset.mpr (List.getElem_mem hi),?_⟩
    rw [← hh,rawMove_spec]
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,ht⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    obtain ⟨jt,hj⟩ := existsIndex i (hr.2.1 ▸ hi)
    have ht' := hr.2.2.1 jt
    rw [hj,getElem!_pos r.moved _ hi,ht] at ht'
    exact mem_image.mpr ⟨jt,mem_univ _, by rw [← rawMove_spec,ht']⟩

theorem rowSeven {tests : List Mask} {r : OrbitRow} (hr : ValidRow tests r) :
    ∀ b ∈ rowOrbit r, b.card = 7 := by
  intro B h
  obtain ⟨jt,_,rfl⟩ := mem_image.mp h
  rw [card_image_of_injective _ (pointImage_inj jt)]
  exact hr.1

theorem rowCard {tests : List Mask} {r : OrbitRow} (hr : ValidRow tests r) (nd : r.moved.Nodup) :
    (rowOrbit r).card = 80 := by
  rw [realizes hr,decodedSize _ nd,hr.2.1]

theorem rowCount_spec {tests : List Mask} {r : OrbitRow} (hr : ValidRow tests r)
    (nd : r.moved.Nodup) (t : Mask) : countAcross (rowOrbit r) (ofMask t.val) = rowCount r t := by
  rw [realizes hr]
  have e : (decode r.moved.toFinset).filter (fun B => ofMask t.val ⊆ B) =
      decode (r.moved.filter (contained t)).toFinset := by
    ext B
    simp only [decode,mem_filter,mem_image,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨⟨m,hm,rfl⟩,hb⟩
      exact ⟨m,⟨hm,by simpa [contained] using (subsetMask_iff _ _ t.isLt).mp hb⟩,rfl⟩
    · rintro ⟨m,⟨hm,hb⟩,rfl⟩
      exact ⟨⟨m,hm,rfl⟩,(subsetMask_iff _ _ t.isLt).mpr (by simpa [contained] using hb)⟩
  unfold countAcross rowCount
  rw [e,decodedSize _ (nd.filter _)]

theorem indexTenCard {H : Family} (h : Index 10 H) : H.card = 160 := by
  let T := (univ : Block).powersetCard 3
  have e : (∑ t ∈ T, countAcross H t) = ∑ B ∈ H, countWithin T B := incidence_sum H T
  have left : (∑ t ∈ T, countAcross H t) = 560*10 := by
    calc
      _ = ∑ _t ∈ T, 10 := sum_congr rfl (fun t ht => h.2 t (mem_powersetCard.mp ht).2)
      _ = _ := by norm_num [T,card_powersetCard]; decide
  have right : (∑ B ∈ H, countWithin T B) = H.card*35 := by
    calc
      _ = ∑ _B ∈ H, 35 := by
        apply sum_congr rfl
        intro B hB
        have he : T.filter (fun t => t ⊆ B) = B.powersetCard 3 := by
          ext t; simp [T,mem_powersetCard,and_comm]
        simp [countWithin,he,card_powersetCard,h.1 B hB]
        decide
      _ = _ := by simp
  omega

theorem code_add (tests : List Mask) (f g : Mask → Nat) :
    codeOf tests f + codeOf tests g = codeOf tests (fun t => f t + g t) := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    simp only [codeOf,List.foldr_cons] at ih ⊢
    omega

theorem code_congr (tests : List Mask) (f g : Mask → Nat) (eq : ∀ t ∈ tests, f t = g t) :
    codeOf tests f = codeOf tests g := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    have h := ih (fun t ht => eq t (List.mem_cons_of_mem _ ht))
    simp only [codeOf,List.foldr_cons] at h ⊢
    rw [h,eq t (by simp)]

private theorem disjointRows (rows : List OrbitRow)
    (hd : rows.Pairwise (fun r s => List.Disjoint r.moved s.moved))
    {r s : OrbitRow} (hr : r ∈ rows) (hs : s ∈ rows) (hne : r ≠ s) :
    List.Disjoint r.moved s.moved := by
  induction rows with
  | nil => simp at hr
  | cons q qs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hr with hq | hr'
    · rcases List.mem_cons.mp hs with hq' | hs'
      · exact False.elim (hne (hq.trans hq'.symm))
      · exact hq.symm ▸ head _ hs'
    · rcases List.mem_cons.mp hs with hq' | hs'
      · exact hq'.symm ▸ (head _ hr').symm
      · exact ih rest hr' hs'

theorem allSevenCoverage (tests : List Mask) (rows : List OrbitRow)
    (hv : ∀ r ∈ rows, ValidRow tests r)
    (hn : (rows.flatMap OrbitRow.moved).Nodup) (hl : (rows.flatMap OrbitRow.moved).length = 11440) :
    ∀ B : Block, B.card = 7 → ∃ r ∈ rows, B ∈ rowOrbit r := by
  let U := decode (rows.flatMap OrbitRow.moved).toFinset
  let all := (univ : Block).powersetCard 7
  have membership (a : Block) (ha : a ∈ U) : ∃ r ∈ rows, a ∈ rowOrbit r := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
    refine ⟨r,hr,?_⟩
    rw [realizes (hv r hr)]
    exact mem_image.mpr ⟨m,List.mem_toFinset.mpr h,rfl⟩
  have sub : U ⊆ all := by
    intro b hb
    obtain ⟨r,hr,hm⟩ := membership b hb
    exact mem_powersetCard.mpr ⟨subset_univ b,rowSeven (hv r hr) b hm⟩
  have card_eq : U.card = all.card := by
    rw [show U.card = _ from decodedSize _ hn, hl]
    simp only [all,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  intro B hB
  exact membership B ((eq_of_subset_of_card_le sub card_eq.ge).symm ▸
    mem_powersetCard.mpr ⟨subset_univ B,hB⟩)

theorem carrier_rows (tests : List Mask) (rows : List OrbitRow)
    (hv : ∀ r ∈ rows, ValidRow tests r)
    (hn : (rows.flatMap OrbitRow.moved).Nodup) (hl : (rows.flatMap OrbitRow.moved).length = 11440)
    (htriples : ∀ t ∈ tests, (ofMask t.val).card = 3)
    {H : Family} (hg : Invariant H) (h : Index 10 H) :
    ∃ r ∈ rows, ∃ s ∈ rows, r ≠ s ∧ H = rowOrbit r ∪ rowOrbit s ∧
      r.code + s.code = codeOf tests (fun _ => 10) := by
  have hH := indexTenCard h
  have hc := allSevenCoverage tests rows hv hn hl
  have hd := List.nodup_flatMap.mp hn
  have existsB : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,hA⟩ := existsB
  obtain ⟨r,hr,hAr⟩ := hc A (h.1 A hA)
  have hsubr : rowOrbit r ⊆ H := orbit_full_of_mem hg hAr hA
  have cr := rowCard (hv r hr) (hd.1 r hr)
  have hnot : ¬ H ⊆ rowOrbit r := fun a => by have := card_le_card a; omega
  obtain ⟨B,hB,hBr⟩ := not_subset.mp hnot
  obtain ⟨s,hs,hBs⟩ := hc B (h.1 B hB)
  have hne : r ≠ s := fun e => hBr (e.symm ▸ hBs)
  have hsubs : rowOrbit s ⊆ H := orbit_full_of_mem hg hBs hB
  have cs := rowCard (hv s hs) (hd.1 s hs)
  have rawDisj := disjointRows rows hd.2 hr hs hne
  have disj : Disjoint (rowOrbit r) (rowOrbit s) := by
    rw [realizes (hv r hr),realizes (hv s hs)]
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨m,hm,he⟩ := mem_image.mp hb
    obtain ⟨n,hn,he'⟩ := mem_image.mp hb'
    have e := ofMask_inj (he.trans he'.symm)
    exact rawDisj (List.mem_toFinset.mp hm) (e.symm ▸ List.mem_toFinset.mp hn)
  have unionEq : H = rowOrbit r ∪ rowOrbit s := by
    apply (eq_of_subset_of_card_le (union_subset hsubr hsubs) _).symm
    rw [card_union_of_disjoint disj,cr,cs,hH]
  refine ⟨r,hr,s,hs,hne,unionEq,?_⟩
  rw [(hv r hr).2.2.2,(hv s hs).2.2.2,code_add]
  apply code_congr
  intro t ht
  rw [←rowCount_spec (hv r hr) (hd.1 r hr),←rowCount_spec (hv s hs) (hd.1 s hs)]
  have f := h.2 _ (htriples t ht)
  rw [unionEq,countAcross,filter_union,card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))] at f
  exact f

theorem validCons {tests : List Mask} {r : OrbitRow} {rs : List OrbitRow}
    (head : ValidRow tests r) (tail : ∀ x ∈ rs, ValidRow tests x) :
    ∀ x ∈ r :: rs, ValidRow tests x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact head
  · exact tail x hx

theorem validAppend {tests : List Mask} {rs ss : List OrbitRow}
    (left : ∀ x ∈ rs, ValidRow tests x) (right : ∀ x ∈ ss, ValidRow tests x) :
    ∀ x ∈ rs ++ ss, ValidRow tests x := by
  intro x hx
  exact (List.mem_append.mp hx).elim (left x) (right x)

def key (r : OrbitRow) : Nat × Nat := (r.seed.val,r.code)

def compareKeys (needed : Nat) (allowed : List (Nat × Nat)) (a b : Nat × Nat) : Bool :=
  a.1 == b.1 || a.2+b.2 != needed || allowed.contains (a.1,b.1)

theorem checkedKeys (needed : Nat) (allowed keys : List (Nat × Nat))
    (hc : keys.all (fun a => keys.all (compareKeys needed allowed a)) = true)
    {a b : Nat × Nat} (ha : a ∈ keys) (hb : b ∈ keys) (hne : a.1 ≠ b.1)
    (hsum : a.2+b.2=needed) : (a.1,b.1) ∈ allowed := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc _ ha) _ hb
  simpa [compareKeys,hne,hsum] using h

def insertMasks (seen : Nat) : List Mask → Option Nat
  | [] => some seen
  | m :: ms => if seen.testBit m.val then none else insertMasks (seen ||| 2^m.val) ms

theorem insertMasks_sound {l : List Mask} {seen out : Nat} (ok : insertMasks seen l = some out) :
    l.Nodup ∧ ∀ m ∈ l, seen.testBit m.val = false := by
  induction l generalizing seen with
  | nil => simp
  | cons m ms ih =>
    cases hm : seen.testBit m.val
    · have h := ih (seen := seen ||| 2^m.val) (by simpa [insertMasks,hm] using ok)
      have hnm : m ∉ ms := by
        intro hm'
        have e := h.2 m hm'
        simp at e
      refine ⟨List.nodup_cons.mpr ⟨hnm,h.1⟩,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hm
      · have hh := h.2 u hu
        rw [Nat.testBit_or] at hh
        cases ht : seen.testBit u.val <;> simp [ht] at hh ⊢
    · simp [insertMasks,hm] at ok

theorem insertMasks_append {l r : List Mask} {seen mid out : Nat}
    (left : insertMasks seen l = some mid) (right : insertMasks mid r = some out) :
    insertMasks seen (l ++ r) = some out := by
  induction l generalizing seen with
  | nil =>
    have e : seen = mid := by simpa [insertMasks] using left
    simpa [e] using right
  | cons m ms ih =>
    cases h : seen.testBit m.val
    · simpa [insertMasks,h] using ih (seen := seen ||| 2^m.val) (by simpa [insertMasks,h] using left)
    · simp [insertMasks,h] at left

end Design16.Halving
