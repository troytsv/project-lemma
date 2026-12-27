module

public import Lemma034.CostBasic

@[expose] public section

namespace Chomp.Loom.Cost
open Bobbin
variable {X : Type} [Volume X]

private theorem secondInput {A B : Type} [Volume A] [Volume B] :
    Fast (fun p : A × B => p.2) :=
  (show Fast (fun p : A × B => p) from Fast.id).snd

/- A scan may leave the forbidden list unchanged. Once it reaches the
   first missing value, all its remaining steps keep that value. -/
private theorem skip_le (s : Nat) (xs : List Nat) (k x : Nat)
    (lo : s ≤ x) (h : x ∉ xs) : skip s xs k ≤ x := by
  induction k generalizing s xs with
  | zero => exact lo
  | succ k ih =>
    rw [skip]
    split
    next a =>
      have ne : x ≠ s := by intro e; exact h (e.symm ▸ a)
      exact ih (s+1) (xs.erase s) (by omega) (fun v => h ((List.mem_erase_of_ne ne).mp v))
    next => exact lo

private theorem scan_eq (s : Nat) (xs : List Nat) :
    probe s xs.length (fun v => decide (v ∈ xs)) = skip s xs xs.length := by
  let t := skip s xs xs.length
  have spec : s ≤ t ∧ t ≤ s + xs.length ∧ t ∉ xs :=
    skip_spec s xs xs.length (Nat.le_refl _)
  obtain ⟨lo, hi, absent⟩ := spec
  have inv (k : Nat) :
      let z := probe s k (fun v => decide (v ∈ xs))
      z ≤ t ∧ (z = t ∨ s + k ≤ z) := by
    induction k with
    | zero => exact ⟨lo, Or.inr (Nat.le_refl _)⟩
    | succ k ih =>
      let z := probe s k (fun v => decide (v ∈ xs))
      change z ≤ t ∧ (z = t ∨ s + k ≤ z) at ih
      let y := if decide (z ∈ xs) then z+1 else z
      change y ≤ t ∧ (y = t ∨ s + (k+1) ≤ y)
      by_cases hz : z ∈ xs
      · have ne : z ≠ t := fun e => absent (e ▸ hz)
        have step : y = z+1 := by simp [y, hz]
        exact ⟨by omega, Or.inr (by omega)⟩
      · have least : t ≤ z := skip_le s xs xs.length z (by omega) hz
        have step : y = z := by simp [y, hz]
        exact ⟨by omega, Or.inl (by omega)⟩
  have last := inv xs.length
  exact Nat.le_antisymm last.1
    (last.2.elim (fun e => Nat.le_of_eq e.symm) (fun h => Nat.le_trans hi h))

private theorem scanFast {s : X → Nat} {xs : X → List Nat}
    (hs : Fast s) (hx : Fast xs) :
    Fast (fun x => skip (s x) (xs x) (xs x).length) := by
  simp only [← scan_eq]
  exact hs.scan (b := fun x v => decide (v ∈ xs x)) hx.length (secondInput.mem hx.up)

/- The word length is a fixed parameter of the program. -/
private theorem wordsFast {n : X → Nat} (hn : Fast n) (k : Nat) :
    Fast (fun x => words (n x) k) := by
  induction k with
  | zero => exact Fast.nil.cons Fast.nil
  | succ k ih =>
    have hw : Fast (fun p : X × Nat => words (n p.1) k) := ih.up
    have ha : Fast (fun p : X × Nat => p.2) := secondInput
    exact Fast.nil.cons (hn.range.flatMap
      (f := fun x i => (words (n x) k).map (List.cons i))
      (hw.map (f := fun p w => p.2 :: w) (ha.up.cons secondInput)))

private theorem erase_filter (n : Nat) (a : List Nat) :
    eraseAll n a = a.filter (fun i => !(decide (i = n))) := by
  induction a with
  | nil => rfl
  | cons i a ih => by_cases h : i = n <;> simp [eraseAll, h, ih]

private def lookup (t : List Nat) (i : Nat) := (t[i]?).getD 0

private theorem sumFast {n : X → Nat} {t a : X → List Nat}
    (hn : Fast n) (ht : Fast t) (ha : Fast a) :
    Fast (fun x => ((eraseAll (n x) (a x)).map (lookup (t x))).sum) := by
  simp only [erase_filter]
  have hi : Fast (fun p : X × Nat => p.2) := secondInput
  have he := ha.filter (f := fun x i => !(decide (i = n x))) (hi.eq hn.up).neg
  exact (he.map (f := fun x i => lookup (t x) i) (ht.up.get hi)).sum

private theorem forbidFast {n : X → Nat} {t a b : X → List Nat}
    (hn : Fast n) (ht : Fast t) (ha : Fast a) (hb : Fast b) :
    Fast (fun x => forbid (lookup (t x)) (n x) (a x) (b x)) := by
  have u := ha.count hn
  have v := hb.count hn
  have sa := sumFast hn ht ha
  have sb := sumFast hn ht hb
  exact v.iflt u ((sb.sub sa).div (u.sub v)) ((sa.sub sb).div (v.sub u))

private theorem badFast {n : X → Nat} {t : X → List Nat}
    (hn : Fast n) (ht : Fast t) :
    Fast (fun x => forbidden (lookup (t x)) (n x)) := by
  let w := fun x => words (n x + 1) 24
  have hw : Fast w := wordsFast (hn.add (Fast.nat 1)) 24
  have hu : Fast (fun p : X × List Nat => w p.1) := hw.up
  have ha : Fast (fun p : X × List Nat => p.2) := secondInput
  exact hw.flatMap (f := fun x a => (w x).map (forbid (lookup (t x)) (n x) a))
    (hu.map (f := fun p b => forbid (lookup (t p.1)) (n p.1) p.2 b)
      (forbidFast hn.up.up ht.up.up ha.up secondInput))

private def pick (n : Nat) (f : Nat → Nat) : Nat :=
  let bad := forbidden f n
  skip (cost n) bad bad.length

private def nextName (p : Nat × List Nat) : Nat := pick p.1 (lookup p.2)

private theorem nextFast : Fast nextName := by
  have hn : Fast (fun p : Nat × List Nat => p.1) :=
    (show Fast (fun p : Nat × List Nat => p) from Fast.id).fst
  have ht : Fast (fun p : Nat × List Nat => p.2) := secondInput
  have hs : Fast (fun p : Nat × List Nat => cost p.1) :=
    (((Fast.nat 4).mul hn).add (Fast.nat 4)).pow 52
  exact scanFast hs (badFast hn ht)

private def nameTab : Nat → List Nat
  | 0 => []
  | n+1 => nameTab n ++ [nextName (n, nameTab n)]

private theorem tabLength (n : Nat) : (nameTab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nameTab, ih]

private theorem readAppend (t : List Nat) (x : Nat) :
    lookup (t ++ [x]) = push (lookup t) t.length x := by
  funext i
  induction t generalizing i with
  | nil => cases i <;> simp [lookup, push]
  | cons y ys ih =>
    cases i with
    | zero => simp [lookup, push]
    | succ i => simpa [lookup, push] using ih i

private theorem readNames (n : Nat) : lookup (nameTab n) = (names n).val := by
  induction n with
  | zero => funext i; simp [lookup, nameTab, names, blank]
  | succ n ih =>
    change lookup (nameTab n ++ [pick n (lookup (nameTab n))]) =
      push (names n).val n (pick n (names n).val)
    rw [readAppend, tabLength, ih]

private theorem tabBound (n x : Nat) (h : x ∈ nameTab n) : x ≤ cost n := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have hx : lookup (nameTab n) i = x := by
    unfold lookup
    rw [List.getElem?_eq_getElem hi]
    exact he
  rw [readNames] at hx
  rw [← hx]
  exact Nat.le_of_lt ((names n).cap i (by simpa only [tabLength] using hi))

/-- Canonical greedy names, including the zero value at every out-of-range index. -/
theorem nameAt {n i : X → Nat} (hn : Fast n) (hi : Fast i) :
    Fast (fun x => (Bobbin.names (n x)).val (i x)) := by
  have ht := Fast.table nameTab nextName nextFast rfl (fun _ => rfl) tabBound
  simp only [← readNames]
  exact (ht.comp hn).get hi

end Chomp.Loom.Cost
