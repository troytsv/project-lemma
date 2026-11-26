import TwentySampleFastTest

namespace CoverForty.TwentySample.ConflictCache
open Finset

def bits : List Nat → Nat
  | [] => 0
  | j :: js => 2^j ||| bits js

theorem testBit_bits (addresses : List Nat) (j : Nat) :
    (bits addresses).testBit j = true ↔ j ∈ addresses := by
  induction addresses with
  | nil => simp [bits]
  | cons a rest ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    rw [eq_comm]

/-- A machine word contains the forbidden set exactly when all its addresses
occur in the query. This equivalence needs no bound on the number of columns. -/
theorem bits_contains {addresses query : List Nat} :
    bits addresses &&& bits query = bits addresses ↔
      ∀ j ∈ addresses, j ∈ query := by
  constructor
  · intro hit j hj
    have h := congrArg (fun n : Nat => n.testBit j) hit
    rw [Nat.testBit_and,(testBit_bits addresses j).mpr hj,Bool.true_and] at h
    exact (testBit_bits query j).mp h
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases h : (bits addresses).testBit j
    · rfl
    · rw [(testBit_bits query j).mpr (sub j ((testBit_bits addresses j).mp h))]
      rfl

def code (A : Array Nat) (j : Nat) : Nat := A[j]?.getD 0

def decode (A : Array Nat) (addresses : List Nat) : List Nat := addresses.map (code A)

def InjectiveCodes (A : Array Nat) : Prop :=
  Set.InjOn (code A) {j | j < A.size}

theorem codes_injective_of_nodup {A : Array Nat} (distinct : A.toList.Nodup) :
    InjectiveCodes A := by
  intro i hi j hj same
  change i < A.size at hi
  change j < A.size at hj
  unfold code at same
  rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj] at same
  apply distinct.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
  simpa using same
structure Cell where
  addresses : List Nat
  mask : Nat
  hint : Nat

def Cell.Valid (c : Cell) (A : Array Nat) (base : List Nat) : Prop :=
  c.addresses.Nodup ∧ (∀ j ∈ c.addresses, j < A.size) ∧
    c.mask = bits c.addresses ∧ rejectAt (decode A c.addresses ++ base) c.hint = true

instance (c : Cell) (A : Array Nat) (base : List Nat) : Decidable (c.Valid A base) := by
  unfold Cell.Valid
  infer_instance

theorem verified_of_indices {A : Array Nat} {base : List Nat} {table : Array Cell}
    (verified : ∀ i : Fin table.size, table[i].Valid A base) :
    ∀ c, c ∈ table.toList → c.Valid A base := by
  intro c member
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
  exact verified ⟨i,hi⟩
def hits (table : Array Cell) (i queryBits : Nat) : Bool :=
  match table[i]? with
  | none => false
  | some c => (c.mask &&& queryBits) == c.mask

theorem cell_excludes {A : Array Nat} (inj : InjectiveCodes A) {base : List Nat}
    {c : Cell} (checked : c.Valid A base) {F : Finset Nat}
    (fits : ColorTree.Fits rowTest base F) {query : List Nat}
    (domain : ∀ j ∈ query, code A j ∈ F) :
    c.mask &&& bits query ≠ c.mask := by
  intro contains
  obtain ⟨distinct,bounds,maskEq,rejected⟩ := checked
  rw [maskEq] at contains
  have contained := bits_contains.mp contains
  have nodup : (decode A c.addresses).Nodup :=
    distinct.map_on (fun a ha b hb e => inj (bounds a ha) (bounds b hb) e)
  have decoded : ∀ m ∈ decode A c.addresses, m ∈ F := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact domain _ (contained _ hj)
  have good := fits _ nodup decoded
  rw [rejectAt_sound _ _ rejected] at good
  cases good

theorem hit_excludes {A : Array Nat} (inj : InjectiveCodes A) {base : List Nat}
    {table : Array Cell} (verified : ∀ c, c ∈ table.toList → c.Valid A base)
    {F : Finset Nat} (fits : ColorTree.Fits rowTest base F) {query : List Nat}
    (domain : ∀ j ∈ query, code A j ∈ F) (i : Nat) :
    hits table i (bits query) = false := by
  unfold hits
  split
  next => rfl
  next c found =>
    have cIn : c ∈ table.toList :=
      List.mem_of_getElem? (by simpa using found)
    exact beq_eq_false_iff_ne.mpr (cell_excludes inj (verified c cIn) fits domain)

/-- It suffices to exclude each distinct size-k list of candidate addresses.
Lifting an actual fitting finset chooses the address of each of its codes. -/
theorem emptyPacking_of_indexed {A : Array Nat} (inj : InjectiveCodes A)
    {k : Nat} {base pool : List Nat} {table : Array Cell}
    (verified : ∀ c, c ∈ table.toList → c.Valid A base)
    (codebook : ∀ m ∈ pool, ∃ j < A.size, code A j = m)
    (complete : ∀ js : List Nat, js.Nodup → js.length = k →
      (∀ j ∈ js, j < A.size ∧ code A j ∈ pool) →
      ∃ i, hits table i (bits js) = true) : EmptyPacking k base pool := by
  classical
  intro F count domain fits
  let address (m : Nat) : Nat := if h : m ∈ pool then (codebook m h).choose else 0
  have fetch (m : Nat) (hm : m ∈ F) :
      address m < A.size ∧ code A (address m) = m := by
    unfold address
    rw [dite_eq_left (domain m hm)]
    exact (codebook m (domain m hm)).choose_spec
  let js := F.toList.map address
  have unique : js.Nodup :=
    F.nodup_toList.map_on (fun m hm n hn eq => by
      have a := (fetch m (Finset.mem_toList.mp hm)).2
      have b := (fetch n (Finset.mem_toList.mp hn)).2
      exact a.symm.trans ((congrArg (code A) eq).trans b))
  have length : js.length = k := by simpa [js] using count
  have inside (j : Nat) (hj : j ∈ js) : j < A.size ∧ code A j ∈ F := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hj
    have mem := Finset.mem_toList.mp hm
    obtain ⟨bound,eq⟩ := fetch m mem
    exact ⟨bound,eq.symm ▸ mem⟩
  obtain ⟨i,forbidden⟩ := complete js unique length (fun j hj =>
    ⟨(inside j hj).1,domain _ (inside j hj).2⟩)
  rw [hit_excludes inj verified fits (fun j hj => (inside j hj).2)] at forbidden
  cases forbidden

private def control : Cell := ⟨[0,1],3,0⟩
example : control.Valid #[15,240] [] := by decide +kernel
example : hits #[control] 0 (bits [2,1,0]) = true := by decide +kernel
example : hits #[control] 0 (bits [2,1]) = false := by decide +kernel
example : hits #[control] 1 (bits [2,1,0]) = false := by decide +kernel
example : ¬ ({control with mask := 2}).Valid #[15,240] [] := by decide +kernel

#print axioms bits_contains
#print axioms hit_excludes
#print axioms emptyPacking_of_indexed
end CoverForty.TwentySample.ConflictCache
