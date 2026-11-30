import TwentySampleSparseTree

namespace CoverForty.TwentySample.ColorTree

/-- One byte tape per node, with child hints in the tree's order. -/
inductive Hints where
  | node (tape : Nat) (children : List Hints)

private def colorQueries (base : List Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: rest =>
    ((rest.filter (· != x)).map (fun y => x :: y :: base)) ++ colorQueries base rest

/-- Omitted pool members first, then nonidentical pairs in each color in
suffix order. Both passes preserve their input order. -/
def hintQueries (base pool : List Nat) (colors : List (List Nat)) (roots : List Nat) :
    List (List Nat) :=
  let live := colors.flatten ++ roots
  ((pool.filter (fun x => !live.contains x)).map (· :: base)) ++
    colors.flatMap (colorQueries base)

def hintByte (tape i : Nat) : Nat := (tape >>> (8*i)) % 256

private def tapeCheckRead (read : Nat → Nat → Nat) (reject : List Nat → Nat → Bool) (tape : Nat) :
    List (List Nat) → Nat → Bool
  | [], _ => true
  | q :: qs, i => reject q (read tape i) && tapeCheckRead read reject tape qs (i+1)

private abbrev tapeCheck := tapeCheckRead hintByte

private def zipCheck (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | p :: ps, h :: hs => f p h && zipCheck f ps hs
  | _, _ => false

/-- Check the local color bound and the bytes for this node's queries. -/
def hintLocal (reject : List Nat → Nat → Bool) (k : Nat)
    (base pool : List Nat) (colors : List (List Nat)) (roots : List Nat) (tape : Nat) : Bool :=
  decide (colors.length ≤ k) && tapeCheck reject tape (hintQueries base pool colors roots) 0

def hintChildPool (colors : List (List Nat)) (roots : List Nat) (x : Nat) : List Nat :=
  sparsePool (colors.flatten ++ roots) roots x

abbrev hintZipCheck := @zipCheck
/-- The tape supplies proposed witnesses only. The supplied rejection test
checks each witness against the corresponding actual row list. -/
def hintCheckRead (read : Nat → Nat → Nat) (reject : List Nat → Nat → Bool) :
    Nat → List Nat → List Nat → Tree → Hints → Bool
  | 0, _, _, _, _ => false
  | k+1, base, pool, .node colors children, .node tape kids =>
    let roots := children.map Prod.fst
    let live := colors.flatten ++ roots
    decide (colors.length ≤ k) &&
    tapeCheckRead read reject tape (hintQueries base pool colors roots) 0 &&
    zipCheck (fun p h => hintCheckRead read reject k (p.1 :: base) (sparsePool live roots p.1) p.2 h)
      children kids

abbrev hintCheck := hintCheckRead hintByte

private theorem tape_sound (read : Nat → Nat → Nat) {reject : List Nat → Nat → Bool} {test : List Nat → Bool}
    (certified : ∀ q w, reject q w = true → test q = false)
    (tape : Nat) (queries : List (List Nat)) (i : Nat)
    (verified : tapeCheckRead read reject tape queries i = true) :
    ∀ q ∈ queries, test q = false := by
  induction queries generalizing i with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp verified
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mem
    · exact certified r (read tape i) head
    · exact ih (i+1) tail r mem

private theorem color_sound (test : List Nat → Bool) (base color : List Nat)
    (falseQueries : ∀ q ∈ colorQueries base color, test q = false) :
    sparsePairs test base color = true := by
  induction color with
  | nil => rfl
  | cons x rest ih =>
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,ih ?_⟩
    · intro y hy
      by_cases eq : x = y
      · simp [eq]
      · have mem : x :: y :: base ∈ colorQueries base (x :: rest) := by
          apply List.mem_append_left
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,by simp [Ne.symm eq]⟩)
        simp [falseQueries _ mem]
    · intro q hq
      exact falseQueries q (List.mem_append_right _ hq)

theorem hintLocal_sound {reject : List Nat → Nat → Bool} {test : List Nat → Bool}
    (certified : ∀ q w, reject q w = true → test q = false)
    {k : Nat} {base pool : List Nat} {colors : List (List Nat)} {roots : List Nat} {tape : Nat}
    (verified : hintLocal reject k base pool colors roots tape = true) :
    let live := colors.flatten ++ roots
    (pool.all (fun x => live.contains x || !test (x :: base)) = true) ∧
      colors.all (sparsePairs test base) = true := by
  let live := colors.flatten ++ roots
  have failed := tape_sound hintByte certified tape (hintQueries base pool colors roots) 0
    (Bool.and_eq_true_iff.mp verified).2
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro x hx
    cases inLive : live.contains x
    · have omitted : (!live.contains x) = true := by rw [inLive]; rfl
      have listed : x :: base ∈ hintQueries base pool colors roots :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,omitted⟩))
      simp [failed _ listed]
    · rfl
  · intro c hc
    apply color_sound
    intro q hq
    exact failed q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hq⟩))

private theorem zip_left {f : α → β → Bool} (xs : List α) (ys : List β)
    (verified : zipCheck f xs ys = true) :
    ∀ x ∈ xs, ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons p ps ih =>
    cases ys with
    | nil => simp [zipCheck] at verified
    | cons h hs =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp verified
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact ⟨h,first⟩
      · exact ih hs rest x mem

theorem hintCheckRead_to_sparse (read : Nat → Nat → Nat) {reject : List Nat → Nat → Bool} {test : List Nat → Bool}
    (certified : ∀ q w, reject q w = true → test q = false)
    (k : Nat) (base pool : List Nat) (tree : Tree) (hints : Hints)
    (verified : hintCheckRead read reject k base pool tree hints = true) :
    sparseCheck test k base pool tree = true := by
  induction k generalizing base pool tree hints with
  | zero => simp [hintCheckRead] at verified
  | succ k ih =>
    obtain ⟨colors,children⟩ := tree
    obtain ⟨tape,kids⟩ := hints
    let roots := children.map Prod.fst
    let live := colors.flatten ++ roots
    obtain ⟨head,sub⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨bound,checks⟩ := Bool.and_eq_true_iff.mp head
    have failed := tape_sound read certified tape (hintQueries base pool colors roots) 0 checks
    have covers : pool.all (fun x => live.contains x || !test (x :: base)) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      cases inLive : live.contains x
      · have omitted : (!live.contains x) = true := by rw [inLive]; rfl
        have listed : x :: base ∈ hintQueries base pool colors roots :=
          List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,omitted⟩))
        simp [failed _ listed]
      · rfl
    have colorsOK : colors.all (sparsePairs test base) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      apply color_sound
      intro q hq
      exact failed q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hq⟩))
    have kidsOK : children.all (fun p =>
        sparseCheck test k (p.1 :: base) (sparsePool live roots p.1) p.2) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨h,yes⟩ := zip_left children kids sub p hp
      exact ih _ _ _ h yes
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bound,covers⟩,colorsOK⟩,kidsOK⟩

theorem hintCheck_to_sparse {reject : List Nat → Nat → Bool} {test : List Nat → Bool}
    (certified : ∀ q w, reject q w = true → test q = false)
    (k : Nat) (base pool : List Nat) (tree : Tree) (hints : Hints)
    (verified : hintCheck reject k base pool tree hints = true) :
    sparseCheck test k base pool tree = true :=
  hintCheckRead_to_sparse hintByte certified k base pool tree hints verified

def hintIndex24 (tape i : Nat) := (tape >>> (24*i)) % (2^24)

example : hintIndex24 (9 + (70000 <<< 24)) 1 = 70000 := by decide +kernel

private def sampleReject (rows : List Nat) (byte : Nat) : Bool := byte == rows.length

example : hintQueries [] [1,2,3,4,5] [[3,2,2,1]] [5] =
    [[4],[3,2],[3,2],[3,1],[2,1],[2,1]] := by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [[1,2]] []) (.node 513 []) = true :=
  by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [[1,2]] []) (.node 1 []) = false :=
  by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [[1,2]] []) (.node 258 []) = false :=
  by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [[2,3]] [(1,.node [] [])])
    (.node 2 []) = false := by decide +kernel

example : hintCheck sampleReject 2 [] [1,2,3] (.node [[2,3]] [(1,.node [] [])])
    (.node 2 [.node 514 []]) = true := by decide +kernel

#print axioms hintCheck_to_sparse
end CoverForty.TwentySample.ColorTree
