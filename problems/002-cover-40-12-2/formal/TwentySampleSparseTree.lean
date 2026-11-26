import TwentySampleColorTree

namespace CoverForty.TwentySample.ColorTree
open Finset

private def pairs (test : List Nat → Bool) (base : List Nat) : List Nat → Bool
  | [] => true
  | x :: rest =>
    rest.all (fun y => x == y || !test (x :: y :: base)) && pairs test base rest

private def sparseChildPool (live roots : List Nat) (x : Nat) :=
  live.filter (fun y => !roots.contains y || decide (x < y))

abbrev sparsePairs := pairs

abbrev sparsePool := sparseChildPool

/-- Unary tests are needed only for rows omitted from the declared live set.
Each pair of positions in one color is checked once. -/
def sparseCheck (test : List Nat → Bool) : Nat → List Nat → List Nat → Tree → Bool
  | 0, _, _, _ => false
  | k+1, base, pool, .node colors children =>
    let roots := children.map Prod.fst
    let live := colors.flatten ++ roots
    decide (colors.length ≤ k) &&
    pool.all (fun x => live.contains x || !test (x :: base)) &&
    colors.all (pairs test base) &&
    children.all (fun p => sparseCheck test k (p.1 :: base) (sparseChildPool live roots p.1) p.2)

private theorem pairs_conflict (test : List Nat → Bool) (base : List Nat)
    {F : Finset Nat} (fits : Fits test base F) {color : List Nat}
    (checked : pairs test base color = true)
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

theorem sparseSound (test : List Nat → Bool) (k : Nat) (base pool : List Nat) (tree : Tree)
    (verified : sparseCheck test k base pool tree = true) (F : Finset Nat)
    (size : F.card = k) (sub : ∀ x ∈ F, x ∈ pool) (fits : Fits test base F) : False := by
  induction k generalizing base pool tree F with
  | zero => simp [sparseCheck] at verified
  | succ k ih =>
    obtain ⟨colors,children⟩ := tree
    let roots := children.map Prod.fst
    let live := colors.flatten ++ roots
    simp only [sparseCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at verified
    obtain ⟨⟨⟨bound,cover⟩,clash⟩,passes⟩ := verified
    have liveMem (x) (hx : x ∈ F) : x ∈ live := by
      have fromPool := cover x (sub x hx)
      have one : test (x :: base) = true := fits [x] (by simp) (by simpa using hx)
      simpa [live,roots,one] using fromPool
    let E := F.filter (fun x => x ∈ roots)
    by_cases pos : E.Nonempty
    · let x := E.min' pos
      have hx := mem_filter.mp (E.min'_mem pos)
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp hx.2
      obtain ⟨j,t⟩ := p
      change j = x at eq
      subst j
      apply ih (x :: base) (sparseChildPool live roots x) t (passes _ hp) (F.erase x)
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
        (fun x y => x ∈ F ∧ y ∈ F) Subset.rfl (by
          intro x hx
          have hc : x ∈ colors.flatten :=
            (List.mem_append.mp (liveMem x hx)).resolve_right (none x hx)
          obtain ⟨c,mc,xc⟩ := List.mem_flatten.mp hc
          exact mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr mc,List.mem_toFinset.mpr xc⟩)
        (fun _ hx _ hy _ => ⟨hx,hy⟩)
        (by
          intro c hc x hx y hy ne members
          exact pairs_conflict test base fits (clash c (List.mem_toFinset.mp hc))
            members.1 members.2 ne (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
      have len := List.toFinset_card_le colors
      omega

private def singleOnly (rows : List Nat) : Bool := rows.length ≤ 1

example : sparseCheck singleOnly 2 [] [1,2] (.node [[1,2]] []) = true := by decide +kernel
example : sparseCheck singleOnly 2 [] [1,2,3] (.node [[1,2]] []) = false := by decide +kernel
example : sparseCheck (fun _ => true) 2 [] [1,2] (.node [[1,2]] []) = false := by decide +kernel

example : sparseCheck singleOnly 2 [] [1,2,3] (.node [[2,3]] [(1,.node [] [])]) = true :=
  by decide +kernel

-- A Fits witness must pass in both orders, so one orientation may refute it.
example : sparseCheck (fun L => L != [1,2]) 2 [] [1,2] (.node [[1,2]] []) = true :=
  by decide +kernel

#print axioms sparseSound
end CoverForty.TwentySample.ColorTree
