import GradedLeaf
import ElevenCore

namespace CoverForty.GradedPrice
open Finset Incidence BranchPrice

structure State where
  fixed : List ℕ
  axes : List ℕ
  lows : List ℕ
  transversals : List ℕ

private def insertOrdered (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | n :: ns => if m ≤ n then m :: n :: ns else n :: insertOrdered m ns

private def orderMasks : List ℕ → List ℕ
  | [] => []
  | m :: ms => insertOrdered m (orderMasks ms)

private theorem mem_insertOrdered (m n : ℕ) (L : List ℕ) :
    n ∈ insertOrdered m L ↔ n = m ∨ n ∈ L := by
  induction L with
  | nil => simp [insertOrdered]
  | cons a L ih =>
    by_cases h : m ≤ a <;> simp [insertOrdered,h,ih,or_left_comm]

private theorem mem_orderMasks (m : ℕ) (L : List ℕ) : m ∈ orderMasks L ↔ m ∈ L := by
  induction L with
  | nil => simp [orderMasks]
  | cons a L ih => simp [orderMasks,mem_insertOrdered,ih]

def refineSorted (pool : List ℕ) (cut : ℕ) : List ℕ :=
  (orderMasks (expand pool cut)).foldl insertMinimal []

theorem refineSorted_dominates {pool : List ℕ} {cut : ℕ} {R : Finset Block}
    (dom : Dominates pool R) (hit : (R ∩ maskRow cut).Nonempty) :
    Dominates (refineSorted pool cut) R := by
  obtain ⟨m,hm,sub⟩ := expand_dominates dom hit
  exact minimize_aux (Or.inl ⟨m,(mem_orderMasks _ _).mpr hm,sub⟩)

def initialSortedPool {d : ℕ} (core : Fin d → ℕ) : List ℕ :=
  (List.ofFn core).foldl refineSorted [0]

theorem initialSorted_dominates {d : ℕ} (core : Fin d → ℕ) {R : Finset Block}
    (meet : ∀ j, (R ∩ maskRow (core j)).Nonempty) :
    Dominates (initialSortedPool core) R := by
  have walk (cuts pool : List ℕ) (start : Dominates pool R)
      (hit : ∀ m ∈ cuts, (R ∩ maskRow m).Nonempty) :
      Dominates (cuts.foldl refineSorted pool) R := by
    induction cuts generalizing pool with
    | nil => exact start
    | cons m ms ih =>
      exact ih _ (refineSorted_dominates start (hit m List.mem_cons_self))
        (fun q hq => hit q (List.mem_cons_of_mem _ hq))
  apply walk _ _ ⟨0,by simp,by simp⟩
  intro m hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact meet j

def State.absent (s : State) (m : ℕ) : State :=
  {s with lows := s.lows.filter (· != m)}

def State.present (s : State) (m : ℕ) : State :=
  {fixed := m :: s.fixed
   axes := s.axes ++ [m]
   lows := s.lows.filter fun t => t != m && (t &&& m) != 0
   transversals := refineSorted s.transversals m}

theorem maskRow_and (m n : ℕ) : maskRow (m &&& n) = maskRow m ∩ maskRow n := by
  ext i
  simp

structure State.Realized (B : Blocks) (s : State) where
  placed : List Point
  distinct : placed.Nodup
  placement : placed.map (row B) = s.fixed.map maskRow
  placedLow : ∀ x ∈ placed, rank B x = 4
  axesPlaced : ∀ m ∈ s.axes, m ∈ s.fixed
  distinctLow : Set.InjOn (row B) {x | x ∉ placed ∧ rank B x = 4}
  lowComplete : ∀ x, x ∉ placed → rank B x = 4 →
    ∃ m ∈ s.lows, row B x = maskRow m
  highComplete : ∀ x, x ∉ placed → 4 < rank B x → Dominates s.transversals (row B x)

def State.Realized.absent {B : Blocks} {s : State} (r : s.Realized B) {m : ℕ}
    (h : ¬∃ x, x ∉ r.placed ∧ row B x = maskRow m) : (s.absent m).Realized B := by
  refine ⟨r.placed,r.distinct,r.placement,r.placedLow,r.axesPlaced,r.distinctLow,?_,r.highComplete⟩
  intro x hx rank4
  obtain ⟨t,ht,eq⟩ := r.lowComplete x hx rank4
  have ne : t ≠ m := by
    rintro rfl
    exact h ⟨x,hx,eq⟩
  exact ⟨t,List.mem_filter.mpr ⟨ht,by simp [ne]⟩,eq⟩

def State.Realized.present {B : Blocks} {s : State} (r : s.Realized B)
    (cov : L14.CoversPairs B) {m : ℕ} (size : (maskRow m).card = 4)
    {x : Point} (outside : x ∉ r.placed) (rowEq : row B x = maskRow m) :
    (s.present m).Realized B := by
  have rx : rank B x = 4 := by change (row B x).card = 4; rw [rowEq,size]
  refine ⟨x :: r.placed,List.nodup_cons.mpr ⟨outside,r.distinct⟩,?_,?_,?_,?_,?_,?_⟩
  · simp only [State.present,List.map_cons,rowEq,r.placement]
  · intro y hy
    rcases List.mem_cons.mp hy with eq | hy
    · simpa [eq] using rx
    · exact r.placedLow y hy
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_cons_of_mem _ (r.axesPlaced t ht)
    · have eq : t = m := List.mem_singleton.mp ht
      exact List.mem_cons.mpr (Or.inl eq)
  · intro y hy z hz eq
    exact r.distinctLow
      ⟨fun h => hy.1 (List.mem_cons_of_mem _ h),hy.2⟩
      ⟨fun h => hz.1 (List.mem_cons_of_mem _ h),hz.2⟩ eq
  · intro y hy ry
    have out : y ∉ r.placed := fun h => hy (List.mem_cons_of_mem _ h)
    obtain ⟨t,ht,ty⟩ := r.lowComplete y out ry
    have ne : t ≠ m := by
      rintro rfl
      exact hy (List.mem_cons.mpr (Or.inl
        (r.distinctLow ⟨out,ry⟩ ⟨outside,rx⟩ (ty.trans rowEq.symm))))
    have hit : (t &&& m) ≠ 0 := by
      intro zero
      have pos := positive_hits cov y x
      rw [hits,ty,rowEq,← maskRow_and,zero,maskRow_zero,card_empty] at pos
      omega
    exact ⟨t,List.mem_filter.mpr ⟨ht,by simp [ne,hit]⟩,ty⟩
  · intro y hy ry
    apply refineSorted_dominates (r.highComplete y (fun h => hy (List.mem_cons_of_mem _ h)) ry)
    rw [← rowEq]
    exact card_pos.mp (positive_hits cov y x)

inductive CaseTree (α : Type)
  | leaf (data : α)
  | low (m : ℕ) (yes no : CaseTree α)

def CaseTree.Valid {α : Type} (check : State → α → Prop) (s : State) : CaseTree α → Prop
  | .leaf data => check s data
  | .low m yes no =>
      (maskRow m).card = 4 ∧
      yes.Valid check (s.present m) ∧ no.Valid check (s.absent m)

/-- The only branching assumption is the presence of a concrete low mask.
If it occurs, move its physical point into the fixed collection. -/
theorem CaseTree.sound {α : Type} {B : Blocks} (cov : L14.CoversPairs B)
    (check : State → α → Prop)
    (leafSound : ∀ s data, s.Realized B → check s data → False)
    (tree : CaseTree α) (s : State)
    (valid : tree.Valid check s) (r : s.Realized B) : False := by
  classical
  induction tree generalizing s with
  | leaf data => exact leafSound s data r valid
  | low m yes no hYes hNo =>
    obtain ⟨size,vYes,vNo⟩ := valid
    by_cases h : ∃ x, x ∉ r.placed ∧ row B x = maskRow m
    · obtain ⟨x,hx,eq⟩ := h
      exact hYes _ vYes (r.present cov size hx eq)
    · exact hNo _ vNo (r.absent h)

/-- At exact doubled count, every residual low type is a singleton once the
two physical copies of every core type have been removed. -/
theorem distinct_residual_low {B : Blocks} {d : ℕ}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (core : Fin d → Finset Block) (coreInjective : Function.Injective core)
    (four : ∀ j, (core j).card = 4) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (exactCount : (ElevenCore.doubledTypes B).card = d) :
    Set.InjOn (row B) {x | x ∉ (univ : Finset (Fin d × Bool)).map slots ∧ rank B x = 4} := by
  classical
  let rows := (univ : Finset (Fin d)).image core
  have cardRows : rows.card = d := by simp [rows,card_image_of_injective _ coreInjective]
  have sub : rows ⊆ ElevenCore.doubledTypes B := by
    intro T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    refine ElevenCore.mem_doubledTypes.mpr ⟨four j,slots (j,false),slots (j,true),?_,
      realizes j false,realizes j true⟩
    intro h
    have q := congrArg Prod.snd (slots.injective h)
    simp at q
  have complete : rows = ElevenCore.doubledTypes B := eq_of_subset_of_card_le sub (by omega)
  intro x hx y _ same
  by_contra ne
  have piece : row B x ∈ rows := complete.symm ▸
    ElevenCore.mem_doubledTypes.mpr ⟨hx.2,x,y,ne,rfl,same.symm⟩
  obtain ⟨j,_,rowEq⟩ := mem_image.mp piece
  let u := slots (j,false)
  let v := slots (j,true)
  have uv : u ≠ v := by
    intro h
    have q := congrArg Prod.snd (slots.injective h)
    simp at q
  have no (c : Bool) : x ≠ slots (j,c) := by
    intro h
    exact hx.1 (mem_map.mpr ⟨_,mem_univ _,h.symm⟩)
  have tri : ({x,u,v} : Finset Point).card = 3 := by
    rw [card_insert_of_notMem (show x ∉ ({u,v} : Finset Point) by simp [no false,no true,u,v])]
    simp [uv]
  have incl : ({x,u,v} : Finset Point) ⊆ univ.filter (fun z => row B z = row B x) := by
    intro z hz
    have h (c : Bool) : row B (slots (j,c)) = row B x := (realizes j c).trans rowEq
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [u,v,h]
  have size := (card_le_card incl).trans (multiplicity_le_two cap cov x hx.2)
  omega

#print axioms CaseTree.sound
#print axioms distinct_residual_low
end CoverForty.GradedPrice
