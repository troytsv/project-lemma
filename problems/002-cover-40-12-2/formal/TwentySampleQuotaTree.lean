import TwentySampleQuotaBound
import TwentySampleSparseTree

namespace CoverForty.TwentySample.QuotaTree
open Finset ColorTree

inductive Tree where
  | node (axis : Option Nat) (dirty : List Nat)
      (colors : List (List Nat)) (children : List (Nat × Tree))

/-- Omit the axis to recover the ordinary color rule. -/
def room (base : List Nat) : Option Nat → Nat
  | none => 0
  | some a => 8 - fastCharge base a

def dirtyValid (base : List Nat) (dirty : List Nat) : Option Nat → Bool
  | none => dirty.isEmpty
  | some a => base.contains a && dirty.all (fun m => decide (1 < fastRank (a &&& m)))

def childPool (colors : List (List Nat)) (roots dirty : List Nat) (x : Nat) : List Nat :=
  sparsePool (colors.flatten ++ (roots ++ dirty)) roots x

def sparseCheck : Nat → List Nat → List Nat → Tree → Bool
  | 0, _, _, _ => false
  | k+1, base, pool, .node axis dirty colors children =>
    let roots := children.map Prod.fst
    let live := colors.flatten ++ (roots ++ dirty)
    dirtyValid base dirty axis &&
    decide (colors.length + room base axis ≤ k) &&
    pool.all (fun x => live.contains x || !rowTest (x :: base)) &&
    colors.all (sparsePairs rowTest base) &&
    children.all (fun p => sparseCheck k (p.1 :: base) (childPool colors roots dirty p.1) p.2)

private theorem dirtyCount_le {base dirty : List Nat} {axis : Option Nat} {F : Finset Nat}
    (fits : Fits rowTest base F) (ok : dirtyValid base dirty axis = true) :
    (F.filter (fun x => x ∈ dirty)).card ≤ room base axis := by
  cases axis with
  | none =>
    have nil : dirty = [] := List.isEmpty_iff.mp ok
    simp [nil, room]
  | some a =>
    have ⟨inBase, allDirty⟩ := Bool.and_eq_true_iff.mp ok
    refine (card_le_card ?_).trans (dirty_card_le_room fits (List.contains_iff_mem.mp inBase))
    intro m hm
    obtain ⟨inF, inDirty⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨inF,of_decide_eq_true (List.all_eq_true.mp allDirty m inDirty)⟩

private theorem pairs_conflict (test : List Nat → Bool) (base : List Nat)
    {F : Finset Nat} (fits : Fits test base F) {color : List Nat}
    (checked : sparsePairs test base color = true)
    {x y : Nat} (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y)
    (cx : x ∈ color) (cy : y ∈ color) : False := by
  induction color with
  | nil => simp at cx
  | cons a tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp checked
    have bad (b : Nat) (ab : a ≠ b) (hb : b ∈ tail)
        (inA : a ∈ F) (inB : b ∈ F) : False := by
      have check := List.all_eq_true.mp first b hb
      have pair : test (a :: b :: base) = true := fits [a,b] (by simp [ab]) (by simpa using And.intro inA inB)
      simp [ab,pair] at check
    rcases List.mem_cons.mp cx with eq | inTail
    · subst x
      exact bad y ne ((List.mem_cons.mp cy).resolve_left ne.symm) hx hy
    rcases List.mem_cons.mp cy with eq | inTail'
    · subst y
      exact bad x ne.symm inTail hy hx
    exact ih rest inTail inTail'

theorem sparseSound (k : Nat) (base pool : List Nat) (tree : Tree)
    (verified : sparseCheck k base pool tree = true) (F : Finset Nat)
    (size : F.card = k) (sub : ∀ x ∈ F, x ∈ pool) (fits : Fits rowTest base F) : False := by
  induction k generalizing base pool tree F with
  | zero => simp [sparseCheck] at verified
  | succ k ih =>
    obtain ⟨axis,dirty,colors,children⟩ := tree
    let roots := children.map Prod.fst
    let live := colors.flatten ++ (roots ++ dirty)
    simp only [sparseCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨dirtyOk,bound⟩,cover⟩,clash⟩,passes⟩ := verified
    have liveMem (x) (hx : x ∈ F) : x ∈ live := by
      have fromPool := cover x (sub x hx)
      have one : rowTest (x :: base) = true := fits [x] (by simp) (by simpa using hx)
      simpa [live,roots,one] using fromPool
    let E := F.filter (fun x => x ∈ roots)
    by_cases pos : E.Nonempty
    · let x := E.min' pos
      have hx := mem_filter.mp (E.min'_mem pos)
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp hx.2
      obtain ⟨j,t⟩ := p
      change j = x at eq
      subst j
      apply ih (x :: base) (sparsePool live roots x) t (passes _ hp) (F.erase x)
      · have h : (F.erase x).card + 1 = F.card := card_erase_add_one hx.1
        omega
      · intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        apply List.mem_filter.mpr
        refine ⟨liveMem y hy,?_⟩
        by_cases hr : y ∈ roots
        · have le := E.min'_le y (mem_filter.mpr ⟨hy,hr⟩)
          simp [lt_of_le_of_ne le (Ne.symm ne),hr,x]
        · simp [hr]
      · intro L no mem
        have absent : x ∉ L := fun h => (mem_erase.mp (mem _ h)).1 rfl
        have nd : (L ++ [x]).Nodup := List.nodup_append_comm.mpr (by simp [no,absent])
        have he := fits (L ++ [x]) nd (by
          intro y hy
          rcases List.mem_append.mp hy with h|h
          · exact (mem_erase.mp (mem _ h)).2
          · simpa only [List.mem_singleton.mp h] using hx.1)
        simpa using he
    · have none (x) (hx : x ∈ F) : x ∉ roots := fun h => pos ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
      let C := F.filter (fun x => x ∉ dirty)
      have Csub : C ⊆ F := Finset.filter_subset _ _
      have h := card_le_color_count C C colors.toFinset List.toFinset
        (fun x y => x ∈ F ∧ y ∈ F) Subset.rfl (by
          intro x hx
          obtain ⟨inF, outDirty⟩ := mem_filter.mp hx
          have hc : x ∈ colors.flatten :=
            (List.mem_append.mp (liveMem x inF)).resolve_right
              (fun h => (List.mem_append.mp h).elim (none x inF) outDirty)
          obtain ⟨c,mc,xc⟩ := List.mem_flatten.mp hc
          exact mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr mc,List.mem_toFinset.mpr xc⟩)
        (fun _ hx _ hy _ => ⟨Csub hx,Csub hy⟩)
        (by
          intro c hc x hx y hy ne members
          exact pairs_conflict rowTest base fits (clash c (List.mem_toFinset.mp hc))
            members.1 members.2 ne (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
      have len := List.toFinset_card_le colors
      have partition : C.card + (F.filter (fun x => x ∈ dirty)).card = F.card := by
        simpa only [not_not] using
          (Finset.card_filter_add_card_filter_not (s := F) (p := fun x => x ∉ dirty))
      have dirtyCount := dirtyCount_le fits dirtyOk
      omega

#print axioms sparseSound
end CoverForty.TwentySample.QuotaTree
