import PriceCertificate

namespace CoverForty.BranchPrice
open Finset Incidence PriceCertificate

/-- An intersecting family crosses every cut on at least one common side. -/
theorem cut_dichotomy {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (r : α → Finset β) (cut : Finset β)
    (intersects : ∀ x ∈ S, ∀ y ∈ S, (r x ∩ r y).Nonempty) :
    (∀ x ∈ S, (r x ∩ cut).Nonempty) ∨ (∀ x ∈ S, (r x ∩ cutᶜ).Nonempty) := by
  classical
  by_cases left : ∀ x ∈ S, (r x ∩ cut).Nonempty
  · exact Or.inl left
  · push Not at left
    obtain ⟨x,hx,miss⟩ := left
    refine Or.inr fun y hy => ?_
    obtain ⟨i,hi⟩ := intersects x hx y hy
    obtain ⟨ix,iy⟩ := mem_inter.mp hi
    refine ⟨i,mem_inter.mpr ⟨iy,mem_compl.mpr fun ic => ?_⟩⟩
    have impossible : i ∈ (∅ : Finset β) := miss ▸ mem_inter.mpr ⟨ix,ic⟩
    simp at impossible

private def residual {d : ℕ} (slots : Fin d × Bool ↪ Point) : Finset Point :=
  univ \ univ.map slots

private theorem residual_card {d : ℕ} (slots : Fin d × Bool ↪ Point) :
    (residual slots).card = 40 - 2*d := by
  simp [residual,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]

/-- The physical residual points have the usual coordinate and excess budgets. -/
private theorem resource_bounds {d : ℕ} (B : Blocks) (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (core : Fin d → Finset Block) (four : ∀ j, (core j).card = 4)
    (slots : Fin d × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core j) :
    (∀ i, ∑ x ∈ residual slots, coordUse (row B x) i ≤ residualCapacity core i) ∧
    (∀ j, ∑ x ∈ residual slots, extraUse (row B x) (core j) ≤ 2) := by
  let fixed : Finset Point := univ.map slots
  let S := residual slots
  constructor
  · intro i
    have fix : ∑ x ∈ fixed, coordUse (row B x) i = 2 * ∑ j, coordUse (core j) i := by
      simp only [fixed,sum_map,Fintype.sum_prod_type,realizes]
      simp [← mul_sum]
    have dis : Disjoint S fixed := disjoint_left.mpr (by simp [S,residual,fixed])
    have whole : S ∪ fixed = univ := sdiff_union_of_subset (subset_univ _)
    have split := sum_union (f := fun x => coordUse (row B x) i) dis
    rw [whole,fix] at split
    have total : ∑ x : Point, coordUse (row B x) i = (B i).card := by
      simp [coordUse,row,sum_ite_mem]
    rw [total] at split
    change (∑ x ∈ S, coordUse (row B x) i) ≤ _
    unfold residualCapacity
    have room := cap i
    omega
  · intro j
    let p := slots (j,false)
    let q := slots (j,true)
    have pFixed : p ∈ fixed := mem_map.mpr ⟨_,mem_univ _,rfl⟩
    have qFixed : q ∈ fixed := mem_map.mpr ⟨_,mem_univ _,rfl⟩
    have hp : row B p = core j := realizes j false
    have hq : row B q = core j := realizes j true
    have neq : q ≠ p := by
      intro h
      have hf := congrArg Prod.snd (slots.injective h)
      simp at hf
    have sub : insert q S ⊆ univ.erase p := by
      intro x hx
      simp only [mem_erase,mem_univ,and_true]
      rcases mem_insert.mp hx with rfl | hx
      · exact neq
      · rintro rfl
        exact (mem_sdiff.mp hx).2 pFixed
    have cost := sum_le_sum_of_subset (f := excess B p) sub
    rw [sum_insert (show q ∉ S from fun h => (mem_sdiff.mp h).2 qFixed)] at cost
    have qCost : excess B p q = 3 := by simp [excess,hits,hp,hq,four]
    have swap (x : Point) : excess B p x = extraUse (row B x) (core j) := by
      simp [excess,hits,extraUse,hp,inter_comm]
    rw [qCost] at cost
    simp_rw [swap] at cost
    have budget := row_budget cap cover p
    have rk : rank B p = 4 := by simp [rank,hp,four]
    simp_rw [rk,swap] at budget
    change (∑ x ∈ S, extraUse (row B x) (core j)) ≤ 2
    omega

def maskRow (m : Nat) : Finset Block := univ.filter fun i => m.testBit i.val

@[simp] theorem mem_maskRow (m : Nat) (i : Block) :
    i ∈ maskRow m ↔ m.testBit i.val = true := by simp [maskRow]

@[simp] theorem maskRow_zero : maskRow 0 = ∅ := by ext i; simp

def complementMask (m : Nat) : Nat := (2^15-1) ^^^ m

@[simp] theorem maskRow_complement (m : Nat) : maskRow (complementMask m) = (maskRow m)ᶜ := by
  ext i
  have h := i.isLt
  simp only [mem_maskRow,mem_compl,complementMask,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,decide_eq_true h]
  cases m.testBit i.val <;> decide

@[simp] theorem maskRow_add_bit (m : Nat) (i : Block) :
    maskRow (m ||| 2^i.val) = insert i (maskRow m) := by
  ext j
  have eq : i.val = j.val ↔ j = i := ⟨fun h => Fin.ext h.symm,fun h => by rw [h]⟩
  simp [Nat.testBit_two_pow,eq,or_comm]

theorem maskRow_subset {m n : Nat} (h : m &&& n = m) : maskRow m ⊆ maskRow n := by
  intro i hi
  have e := congrArg (fun t : Nat => t.testBit i.val) h
  simp [(mem_maskRow ..).mp hi] at e
  exact (mem_maskRow ..).mpr e

def expand (pool : List Nat) (cut : Nat) : List Nat :=
  pool.flatMap fun m => if m &&& cut = 0 then
      ((List.finRange 15).filter fun i => cut.testBit i.val).map (fun i => m ||| 2^i.val)
    else [m]

def Dominates (pool : List Nat) (R : Finset Block) : Prop :=
  ∃ m ∈ pool, maskRow m ⊆ R

theorem expand_dominates {pool : List Nat} {cut : Nat} {R : Finset Block}
    (dom : Dominates pool R) (hit : (R ∩ maskRow cut).Nonempty) :
    Dominates (expand pool cut) R := by
  obtain ⟨m,hm,sub⟩ := dom
  obtain ⟨i,hi⟩ := hit
  by_cases h : m &&& cut = 0
  · refine ⟨m ||| 2^i.val,List.mem_flatMap.mpr ⟨m,hm,?_⟩,?_⟩
    · simp only [ite_eq_left h]
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_finRange _,(mem_maskRow ..).mp (mem_inter.mp hi).2⟩,rfl⟩
    · rw [maskRow_add_bit]
      exact insert_subset (mem_inter.mp hi).1 sub
  · exact ⟨m,List.mem_flatMap.mpr ⟨m,hm,by simp [h]⟩,sub⟩

def insertMinimal (pool : List Nat) (n : Nat) : List Nat :=
  if pool.any (fun m => m &&& n == m) then pool
  else n :: pool.filter (fun m => !(n &&& m == n))

theorem insertMinimal_preserves {pool : List Nat} {n : Nat} {R : Finset Block}
    (oldOrNew : Dominates pool R ∨ maskRow n ⊆ R) :
    Dominates (insertMinimal pool n) R := by
  unfold insertMinimal
  split
  · rename_i check
    rcases oldOrNew with old | sub
    · exact old
    · obtain ⟨m,hm,h⟩ := List.any_eq_true.mp check
      exact ⟨m,hm,(maskRow_subset (by simpa using h)).trans sub⟩
  · rcases oldOrNew with ⟨m,hm,sub⟩ | sub
    · by_cases h : n &&& m = n
      · exact ⟨n,List.mem_cons_self,(maskRow_subset h).trans sub⟩
      · exact ⟨m,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm,by simp [h]⟩),sub⟩
    · exact ⟨n,List.mem_cons_self,sub⟩

theorem minimize_aux {xs acc : List Nat} {R : Finset Block}
    (h : Dominates xs R ∨ Dominates acc R) :
    Dominates (xs.foldl insertMinimal acc) R := by
  induction xs generalizing acc with
  | nil =>
    rcases h with ⟨m,hm,_⟩ | h
    · exact (List.not_mem_nil hm).elim
    · exact h
  | cons m xs ih =>
    apply ih
    rcases h with ⟨n,hn,sub⟩ | old
    · rcases List.mem_cons.mp hn with rfl | tail
      · exact Or.inr (insertMinimal_preserves (Or.inr sub))
      · exact Or.inl ⟨n,tail,sub⟩
    · exact Or.inr (insertMinimal_preserves (Or.inl old))

/-- Precompute a smaller pool by dropping every expansion dominated by a retained subset. -/
def refinePool (pool : List Nat) (cut : Nat) : List Nat :=
  (expand pool cut).foldl insertMinimal []

theorem refine_dominates {pool : List Nat} {cut : Nat} {R : Finset Block}
    (dom : Dominates pool R) (hit : (R ∩ maskRow cut).Nonempty) :
    Dominates (refinePool pool cut) R := by
  obtain ⟨m,hm,sub⟩ := expand_dominates dom hit
  exact minimize_aux (Or.inl ⟨m,hm,sub⟩)


theorem priceCost_mono {d : Nat} (core : Fin d → Finset Block) (cp : Block → Nat)
    (ep : Fin d → Nat) {T R : Finset Block} (sub : T ⊆ R) :
    priceCost core cp ep T ≤ priceCost core cp ep R := by
  unfold priceCost
  apply add_le_add
  · apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    by_cases h : i ∈ T
    · simp [coordUse,h,sub h]
    · simp [coordUse,h]
  · apply sum_le_sum
    intro j _
    apply Nat.mul_le_mul_left
    unfold extraUse
    apply Nat.sub_le_sub_right
    apply card_le_card
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨sub l,r⟩

structure Price (d : Nat) where
  unit : Nat
  coords : Block → Nat
  extras : Fin d → Nat

inductive Tree (d : Nat) where
  | leaf : Price d → Tree d
  | cut : Nat → Tree d → Tree d → Tree d

def leafValid {d : Nat} (core : Fin d → Finset Block) (pool : List Nat)
    (p : Price d) : Prop :=
  ((∑ i, p.coords i * residualCapacity core i) + ∑ j, p.extras j * 2) <
    (40-2*d)*p.unit ∧
  ∀ m ∈ pool, (∀ j, (maskRow m ∩ core j).card ≤ 3) →
    p.unit ≤ priceCost core p.coords p.extras (maskRow m)

instance {d : Nat} (core : Fin d → Finset Block) (pool : List Nat) (p : Price d) :
    Decidable (leafValid core pool p) := by unfold leafValid; infer_instance

def Tree.Valid {d : Nat} (core : Fin d → Finset Block) (pool : List Nat) : Tree d → Prop
  | .leaf p => leafValid core pool p
  | .cut m l r =>
    l.Valid core (refinePool pool m) ∧ r.Valid core (refinePool pool (complementMask m))

private def treeDecidable {d : Nat} (core : Fin d → Finset Block) (pool : List Nat) :
    (tree : Tree d) → Decidable (tree.Valid core pool)
  | .leaf p => inferInstanceAs (Decidable (leafValid core pool p))
  | .cut m l r =>
    letI := treeDecidable core (refinePool pool m) l
    letI := treeDecidable core (refinePool pool (complementMask m)) r
    inferInstanceAs (Decidable
      (l.Valid core (refinePool pool m) ∧ r.Valid core (refinePool pool (complementMask m))))

instance {d : Nat} (core : Fin d → Finset Block) (pool : List Nat) (tree : Tree d) :
    Decidable (tree.Valid core pool) := treeDecidable core pool tree


private theorem tree_sound {d : Nat} {B : Blocks} (core : Fin d → Finset Block)
    (slots : Fin d × Bool ↪ Point) (tree : Tree d) {pool : List Nat}
    (valid : tree.Valid core pool)
    (dom : ∀ x ∈ residual slots, Dominates pool (row B x))
    (cover : L14.CoversPairs B)
    (coord : ∀ i, ∑ x ∈ residual slots, coordUse (row B x) i ≤ residualCapacity core i)
    (extra : ∀ j, ∑ x ∈ residual slots, extraUse (row B x) (core j) ≤ 2) : False := by
  induction tree generalizing pool with
  | cut m l r hl hr =>
    obtain ⟨lv,rv⟩ := valid
    have intersect (x : Point) (_ : x ∈ residual slots) (y : Point) (_ : y ∈ residual slots) :
        (row B x ∩ row B y).Nonempty := card_pos.mp (positive_hits cover x y)
    rcases cut_dichotomy (residual slots) (row B) (maskRow m) intersect with yes | no
    · exact hl lv (fun x hx => refine_dominates (dom x hx) (yes x hx))
    · exact hr rv (fun x hx => refine_dominates (dom x hx) (by simpa using no x hx))
  | leaf p =>
    obtain ⟨shortfall,pointwise⟩ := valid
    let S := residual slots
    have minimum (x : Point) (hx : x ∈ S) :
        p.unit ≤ priceCost core p.coords p.extras (row B x) := by
      obtain ⟨m,hm,sub⟩ := dom x hx
      apply (pointwise m hm ?_).trans (priceCost_mono core p.coords p.extras sub)
      intro j
      have use := single_le_sum (f := fun y => extraUse (row B y) (core j))
        (fun _ _ => Nat.zero_le _) hx
      have hc := extra j
      have small : (row B x ∩ core j).card ≤ 3 := by
        simp only [S,extraUse] at use hc
        omega
      apply le_trans _ small
      apply card_le_card
      intro i hi
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨sub a,b⟩
    let usage : Block ⊕ Fin d → Point → Nat :=
      Sum.elim (fun i x => coordUse (row B x) i) (fun j x => extraUse (row B x) (core j))
    let limits : Block ⊕ Fin d → Nat := Sum.elim (residualCapacity core) (fun _ => 2)
    let prices : Block ⊕ Fin d → Nat := Sum.elim p.coords p.extras
    apply sound S usage limits prices p.unit
    · intro x hx
      simpa [usage,prices,Fintype.sum_sum_type,priceCost] using minimum x hx
    · rintro (i | j)
      · exact coord i
      · exact extra j
    · simpa [S,limits,prices,Fintype.sum_sum_type,residual_card] using shortfall

def initialPool {d : Nat} (coreMasks : Fin d → Nat) : List Nat :=
  (List.ofFn coreMasks).foldl refinePool [0]

private theorem fold_dominates (cuts : List Nat) {pool : List Nat} {R : Finset Block}
    (dom : Dominates pool R) (hits : ∀ m ∈ cuts, (R ∩ maskRow m).Nonempty) :
    Dominates (cuts.foldl refinePool pool) R := by
  induction cuts generalizing pool with
  | nil => exact dom
  | cons m ms ih =>
    exact ih (refine_dominates dom (hits m List.mem_cons_self))
      (fun a ha => hits a (List.mem_cons_of_mem _ ha))

/-- A verified price tree excludes all physical covers realizing its doubled core. -/
theorem exclude_branched_doubled_core {d : Nat} {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (coreMasks : Fin d → Nat)
    (four : ∀ j, (maskRow (coreMasks j)).card = 4)
    (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (coreMasks j))
    (tree : Tree d)
    (valid : tree.Valid (fun j => maskRow (coreMasks j)) (initialPool coreMasks)) : False := by
  obtain ⟨co,ex⟩ := resource_bounds B cap cov _ four slots realizes
  apply tree_sound (fun j => maskRow (coreMasks j)) slots tree valid _ cov co ex
  intro x _
  apply fold_dominates
  · exact ⟨0,by simp,by simp⟩
  · intro m hm
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
    rw [← hj,← realizes j false]
    exact card_pos.mp (positive_hits cov x (slots (j,false)))

/-- Every row meets the complement of any set of at most three coordinates.
Such redundant cuts can raise the rank of the minimal masks before pricing. -/
theorem exclude_with_short_masks {d : Nat} {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (coreMasks : Fin d → Nat)
    (four : ∀ j, (maskRow (coreMasks j)).card = 4)
    (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (coreMasks j))
    (short : List Nat) (small : ∀ m ∈ short, (maskRow m).card < 4)
    (tree : Tree d) (valid : tree.Valid (fun j => maskRow (coreMasks j))
      ((short.map complementMask).foldl refinePool (initialPool coreMasks))) : False := by
  classical
  obtain ⟨co,ex⟩ := resource_bounds B cap cov _ four slots realizes
  apply tree_sound _ slots tree valid _ cov co ex
  intro x _
  apply fold_dominates
  · apply fold_dominates
    · exact ⟨0,by simp,by simp⟩
    · intro m hm
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
      rw [← hj,← realizes j false]
      exact card_pos.mp (positive_hits cov x (slots (j,false)))
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    have size := min_rank cap cov x
    change 4 ≤ (row B x).card at size
    have nsub : ¬ row B x ⊆ maskRow k :=
      fun h => (Nat.not_lt_of_ge ((card_le_card h).trans' size)) (small k hk)
    obtain ⟨i,hi,miss⟩ := not_subset.mp nsub
    exact ⟨i,mem_inter.mpr ⟨hi,by simpa using miss⟩⟩

#print axioms exclude_branched_doubled_core

end CoverForty.BranchPrice
