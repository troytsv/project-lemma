import Schedule

/-!
# Problem 025 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `ZebraWidths.sizes7`. -/
def claim_width_7 : Prop :=
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if
    n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n)) ∧
    ((∃ f : Fin m → Fin n × Fin 7, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if
    n < 8 then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n))

/-- Proof: `ZebraWidths.sizes8`. -/
def claim_width_8 : Prop :=
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if
    n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array
    ℕ)[n%6]?.getD 0)) ∧
    ((∃ f : Fin m → Fin n × Fin 8, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ↔ m ≤ (if
    n < 9 then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array
    ℕ)[n%6]?.getD 0))

/-- Proof: `ZebraWidths.maxima`. -/
def claim_maxima : Prop :=
  ∀ n : ℕ,
    IsGreatest {m | (∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 =
    j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (if n < 8
    then (#[0,1,1,3,12,29,36,39] : Array ℕ)[n]?.getD 0 else 6*n) ∧
    IsGreatest {m | (∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i j : Fin m, i.val + 1 =
    j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (if n < 9
    then (#[0,1,1,3,12,34,41,48,55] : Array ℕ)[n]?.getD 0 else 8*n - (#[7,7,8,9,8,7] : Array
    ℕ)[n%6]?.getD 0)

/-- Proof: `ZebraWidths.onset`. -/
def claim_onsets : Prop :=
  IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | (∃ f : Fin m → Fin 7 × Fin n, Function.Injective f ∧ ∀ i
    j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (6*n)} 8
    ∧
  IsLeast {a : ℕ | ∀ n ≥ a, IsGreatest {m | (∃ f : Fin m → Fin 8 × Fin n, Function.Injective f ∧ ∀ i
    j : Fin m, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)} (8*n -
    (#[7,7,8,9,8,7] : Array ℕ)[n%6]?.getD 0)} 9

/-- Proof: `Corners.minority`. -/
def claim_corner_colour : Prop :=
  ∀ f : Fin 39 → Fin 7 × Fin 7,
    (Function.Injective f ∧ ∀ i j : Fin 39, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) → ((f
    0).1.val + (f 0).2.val) % 2 = 1

/-- Proof: `Reader.original`. -/
def claim_eight_by_15 : Prop :=
  (∃ f : Fin 111 → Fin 8 × Fin 15, Function.Injective f ∧ ∀ i j : Fin 111, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ∧ ¬ (∃ f :
    Fin 112 → Fin 8 × Fin 15, Function.Injective f ∧ ∀ i j : Fin 112, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)

/-- Proof: `Reader.nextCase`. -/
def claim_eight_by_21 : Prop :=
  (∃ f : Fin 159 → Fin 8 × Fin 21, Function.Injective f ∧ ∀ i j : Fin 159, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) ∧ ¬ (∃ f :
    Fin 160 → Fin 8 × Fin 21, Function.Injective f ∧ ∀ i j : Fin 160, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)

/-- Proof: `Choices.billion`. -/
def claim_distinct_sets : Prop :=
  ∃ family : Fin 1073741824 → Fin 240 → Fin 7 × Fin 40,
    (∀ u, (Function.Injective (family u) ∧ ∀ i j : Fin 240, i.val + 1 = j.val →
      (((family u) i).1.val - (((family u) j).1.val : ℤ)) ^ 2 + (((family u) i).2.val - (((family u)
    j).2.val : ℤ)) ^ 2 = 13) ∧ family u 0 = (1,0) ∧ family u 239 = (5,1)) ∧
    Function.Injective (fun u => Set.range (family u)) ∧ ¬ (∃ f : Fin 241 → Fin 7 × Fin 40,
    Function.Injective f ∧ ∀ i j : Fin 241, i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13)

/-- Proof: `ZebraWidths.schedule`. -/
def claim_forced_positions : Prop :=
  ∀ (n : ℕ) (_hn : 8 ≤ n) (f : Fin (6*n) → Fin 7 × Fin n), (Function.Injective f ∧ ∀ i j : Fin
    (6*n), i.val + 1 = j.val →
      ((f i).1.val - ((f j).1.val : ℤ)) ^ 2 + ((f i).2.val - ((f j).2.val : ℤ)) ^ 2 = 13) →
    ∀ i : Fin (6*n), (2 ≤ (f i).1.val ∧ (f i).1.val ≤ 4) ↔
    (i.val < 2*((3*n + ((f ⟨0,by omega⟩).1.val + (f ⟨0,by omega⟩).2.val) % 2)/2) ∧ i.val%2=1) ∨
    (2*((3*n + ((f ⟨0,by omega⟩).1.val + (f ⟨0,by omega⟩).2.val) % 2)/2) ≤ i.val ∧ i.val%2=0)

/-- Proof: `Splice.Windows.family`. -/
def claim_free_columns : Prop :=
  ∀ (n : ℕ) (_hn : 10 ≤ n),
    ∃ (f : (Fin (6 * ((n-10)/6)) → Bool) → Fin (6*n) → Fin 7 × Fin n) (x y : Fin 7 × Fin n),
      (∀ s, (Function.Injective (f s) ∧ ∀ i j : Fin (6*n), i.val + 1 = j.val →
      (((f s) i).1.val - (((f s) j).1.val : ℤ)) ^ 2 + (((f s) i).2.val - (((f s) j).2.val : ℤ)) ^ 2
    = 13) ∧ f s ⟨0,by omega⟩ = x ∧ f s ⟨6*n-1,by omega⟩ = y) ∧
      Function.Injective (fun s => Set.range (f s))

end RefereeStatement
