import TwentySampleColorBound

/-! A finite certificate for a hereditary row test. Each node gives independent color
classes and a set of exceptional rows. A solution must use an exception if the classes
alone cannot reach the required cardinality. Every possible least exception is checked. -/
namespace CoverForty.TwentySample.ColorTree
open Finset

inductive Tree where
  | node (colors : List (List Nat)) (exceptions : List (Nat × Tree))

def Fits (test : List Nat → Bool) (base : List Nat) (F : Finset Nat) : Prop :=
  ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x ∈ F) → test (L ++ base) = true

private def childPool (live roots : List Nat) (x : Nat) :=
  live.filter (fun y => !roots.contains y || decide (x < y))

def check (test : List Nat → Bool) : Nat → List Nat → List Nat → Tree → Bool
  | 0, _, _, _ => false
  | k+1, base, pool, .node colors children =>
    let live := pool.filter (fun x => test (x :: base))
    let roots := children.map Prod.fst
    decide (colors.length ≤ k) &&
    live.all (fun x => roots.contains x || colors.any (fun c => c.contains x)) &&
    colors.all (fun c => c.all (fun x => c.all (fun y => x == y || !test (x :: y :: base)))) &&
    children.all (fun p => check test k (p.1 :: base) (childPool live roots p.1) p.2)

theorem sound (test : List Nat → Bool) (k : Nat) (base pool : List Nat) (tree : Tree)
    (verified : check test k base pool tree = true) (F : Finset Nat)
    (size : F.card = k) (sub : ∀ x ∈ F, x ∈ pool) (fits : Fits test base F) : False := by
  induction k generalizing base pool tree F with
  | zero => simp [check] at verified
  | succ k ih =>
    obtain ⟨colors,children⟩ := tree
    let live := pool.filter (fun x => test (x :: base))
    let roots := children.map Prod.fst
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at verified
    obtain ⟨⟨⟨bound,cover⟩,clash⟩,passes⟩ := verified
    have liveMem (x) (hx : x ∈ F) : x ∈ live := List.mem_filter.mpr
      ⟨sub x hx, fits [x] (by simp) (by simpa using hx)⟩
    let E := F.filter (fun x => x ∈ roots)
    by_cases pos : E.Nonempty
    · let x := E.min' pos
      have hx := mem_filter.mp (E.min'_mem pos)
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp hx.2
      obtain ⟨j,t⟩ := p
      change j = x at eq
      subst j
      apply ih (x :: base) (childPool live roots x) t (passes _ hp) (F.erase x)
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
      have h := card_le_color_count F F colors.toFinset List.toFinset
        (fun x y => test (x :: y :: base) = true) Subset.rfl (by
          intro x hx
          have hc := cover x (liveMem x hx)
          change (roots.contains x || colors.any (fun c => c.contains x)) = true at hc
          have hit : colors.any (fun c => c.contains x) = true := by simpa [none x hx] using hc
          obtain ⟨c,mc,xc⟩ := List.any_eq_true.mp hit
          exact mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr mc,List.mem_toFinset.mpr (by simpa using xc)⟩)
        (by
          intro x hx y hy ne
          exact fits [x,y] (by simp [ne]) (by simpa using And.intro hx hy))
        (by
          intro c hc x hx y hy ne
          have h := clash c (List.mem_toFinset.mp hc) x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
          simpa [ne] using h)
      have len := List.toFinset_card_le colors
      omega

#print axioms sound
end CoverForty.TwentySample.ColorTree
