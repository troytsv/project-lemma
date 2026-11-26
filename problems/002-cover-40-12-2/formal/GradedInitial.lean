import GradedChecker

namespace CoverForty.GradedPrice
open Finset Incidence BranchPrice

def chooseMasks : List Block → ℕ → List ℕ
  | _, 0 => [0]
  | [], _+1 => []
  | i :: is, n+1 => (chooseMasks is n).map (fun m => m ||| 2^i.val) ++ chooseMasks is (n+1)

private theorem chooseMasks_complete (L : List Block) {n : ℕ} {R : Finset Block}
    (sub : R ⊆ L.toFinset) (size : R.card = n) :
    ∃ m ∈ chooseMasks L n, maskRow m = R := by
  induction L generalizing n R with
  | nil =>
    have e : R = ∅ := by simpa using sub
    subst R
    have hz : n = 0 := by simpa using size.symm
    subst n
    exact ⟨0,by simp [chooseMasks],maskRow_zero⟩
  | cons i is ih =>
    cases n with
    | zero =>
      have eq : R = ∅ := card_eq_zero.mp size
      exact ⟨0,by simp [chooseMasks],maskRow_zero.trans eq.symm⟩
    | succ n =>
      by_cases hi : i ∈ R
      · have narrower : R.erase i ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub (mem_of_mem_erase hx))
          rcases List.mem_cons.mp h with e | h
          · exact False.elim ((mem_erase.mp hx).1 e)
          · exact List.mem_toFinset.mpr h
        have card : (R.erase i).card = n := by
          have := card_erase_add_one hi
          omega
        obtain ⟨m,hm,eq⟩ := ih narrower card
        refine ⟨m ||| 2^i.val,?_,?_⟩
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m,hm,rfl⟩))
        · rw [maskRow_add_bit,eq,insert_erase hi]
      · have narrower : R ⊆ is.toFinset := by
          intro x hx
          have h := List.mem_toFinset.mp (sub hx)
          rcases List.mem_cons.mp h with rfl | h
          · exact False.elim (hi hx)
          · exact List.mem_toFinset.mpr h
        obtain ⟨m,hm,eq⟩ := ih narrower size
        exact ⟨m,List.mem_append.mpr (Or.inr hm),eq⟩

/-- Every physical row of the prescribed rank has a numeric representative. -/
theorem rankMask_complete {n : ℕ} {R : Finset Block} (size : R.card = n) :
    ∃ m ∈ chooseMasks (List.finRange 15) n, maskRow m = R :=
  chooseMasks_complete _ (fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)) size

def State.initial {d : ℕ} (core : Fin d → ℕ) : State where
  fixed := (List.ofFn core) ++ (List.ofFn core)
  axes := List.ofFn core
  lows := (chooseMasks (List.finRange 15) 4).filter fun m =>
    (List.ofFn core).all fun t => (m &&& t) != 0
  transversals := initialSortedPool core

noncomputable def realize_initial {B : Blocks} {d : ℕ}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (core : Fin d → ℕ) (coreInjective : Function.Injective (fun j => maskRow (core j)))
    (size : ∀ j, (maskRow (core j)).card = 4) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (core j))
    (exactCount : (ElevenCore.doubledTypes B).card = d) : (State.initial core).Realized B := by
  let one (b : Bool) : List Point := (List.finRange d).map fun j => slots (j,b)
  let placed := one false ++ one true
  have oneNodup (b : Bool) : (one b).Nodup :=
    (List.nodup_finRange d).map (fun _ _ e => congrArg Prod.fst (slots.injective e))
  have nodup : placed.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨oneNodup false,oneNodup true,?_⟩
    intro x hx hy
    obtain ⟨i,_,ei⟩ := List.mem_map.mp hx
    obtain ⟨j,_,ej⟩ := List.mem_map.mp hy
    have clash := congrArg Prod.snd (slots.injective (ei.trans ej.symm))
    simp at clash
  have placedEq (x : Point) : x ∈ placed ↔ x ∈ (univ : Finset (Fin d × Bool)).map slots := by
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
    · intro h
      obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp h
      cases b
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  have meet (x : Point) (j : Fin d) : (row B x ∩ maskRow (core j)).Nonempty := by
    rw [← realizes j false]
    exact card_pos.mp (positive_hits cov x (slots (j,false)))
  refine ⟨placed,nodup,?_,?_,?_,?_,?_,?_⟩
  · simp only [placed,one,State.initial,List.ofFn_eq_map,List.map_append,List.map_map,
      Function.comp_def,realizes]
  · intro x hx
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp ((placedEq x).mp hx)
    change (row B (slots (j,b))).card = 4
    rw [realizes,size]
  · intro m hm
    exact List.mem_append.mpr (Or.inl hm)
  · intro x hx y hy eq
    exact distinct_residual_low cap cov _ coreInjective size slots realizes exactCount
      ⟨fun h => hx.1 ((placedEq x).mpr h),hx.2⟩ ⟨fun h => hy.1 ((placedEq y).mpr h),hy.2⟩ eq
  · intro x _ low4
    obtain ⟨m,hm,eq⟩ := chooseMasks_complete (List.finRange 15) (R := row B x)
      (by intro i _; exact List.mem_toFinset.mpr (List.mem_finRange _)) low4
    refine ⟨m,List.mem_filter.mpr ⟨hm,?_⟩,eq.symm⟩
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    have ne : (m &&& core j) ≠ 0 := by
      intro h
      have p := meet x j
      rw [← eq,← maskRow_and,h,maskRow_zero] at p
      exact not_nonempty_empty p
    simp [ne]
  · intro x _ _
    exact initialSorted_dominates core (meet x)

def checkTree : State → CaseTree Leaf → Prop := CaseTree.Valid checkLeaf

private def checkDecidable (s : State) (t : CaseTree Leaf) : Decidable (checkTree s t) :=
  match t with
  | .leaf l => inferInstanceAs (Decidable (checkLeaf s l))
  | .low m l r =>
    letI := checkDecidable (s.present m) l
    letI := checkDecidable (s.absent m) r
    inferInstanceAs (Decidable ((maskRow m).card = 4 ∧ checkTree (s.present m) l ∧
      checkTree (s.absent m) r))

instance (s : State) (t : CaseTree Leaf) : Decidable (checkTree s t) := checkDecidable s t

theorem exclude_graded_core {B : Blocks} {d : ℕ}
    (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (core : Fin d → ℕ) (coreInjective : Function.Injective (fun j => maskRow (core j)))
    (size : ∀ j, (maskRow (core j)).card = 4) (slots : Fin d × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (core j))
    (exactCount : (ElevenCore.doubledTypes B).card = d)
    (tree : CaseTree Leaf) (valid : checkTree (State.initial core) tree) : False :=
  CaseTree.sound cov checkLeaf (checkLeaf_sound cap cov) tree _ valid
    (realize_initial cap cov core coreInjective size slots realizes exactCount)

#print axioms exclude_graded_core
end CoverForty.GradedPrice
