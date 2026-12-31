import Init

/- Short strict traceability codes. The order of positions is physical.
   Letters are numbered from zero. A code or coalition lists its words once.
   The last five declarations are target propositions, not proofs. -/
namespace ShortTrace
set_option autoImplicit false

abbrev Word (n q : Nat) := Fin n → Fin q
abbrev Code (n q : Nat) := List (Word n q)

variable {n q : Nat}

def hits (x z : Word n q) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (x i = z i))

def agree (x z : Word n q) : Nat := (hits x z).length

def Desc (Y : Code n q) (z : Word n q) : Prop :=
  ∀ i, ∃ y ∈ Y, y i = z i

def Traces (C : Code n q) (t : Nat) : Prop :=
  ∀ Y : Code n q, Y.Nodup → Y ≠ [] → Y.length ≤ t → Y ⊆ C →
    ∀ z : Word n q, Desc Y z →
      ∀ x ∈ C, x ∉ Y → ∃ y ∈ Y, agree x z < agree y z

def Mark (C : Code n q) (x : Word n q) (i : Fin n) : Prop :=
  ∃ y ∈ C, y ≠ x ∧ y i = x i

def Repeated (C : Code n q) : Prop := ∀ i, ∃ x ∈ C, Mark C x i

def ConstantAt (C : Code n q) (i : Fin n) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x i = y i

def NoConstant (C : Code n q) : Prop := ∀ i, ¬ ConstantAt C i

def Single (C : Code n q) : Prop :=
  ∀ x ∈ C, ∀ i j, Mark C x i → Mark C x j → i = j

def SingleOff (C : Code n q) (a : Fin n) : Prop :=
  ∀ x ∈ C, ∀ i j, i ≠ a → j ≠ a → Mark C x i → Mark C x j → i = j

/-- The two positions need not be distinct. -/
def TwoSlots (P : Fin n → Prop) : Prop := ∃ a b, ∀ i, P i → i = a ∨ i = b

def TwoMarks (C : Code n q) : Prop := ∀ y ∈ C, TwoSlots (Mark C y)

def Optimum (n q t : Nat) (allow : Code n q → Prop) (m : Nat) : Prop :=
  (∀ C : Code n q, C.Nodup → Traces C t → allow C → C.length ≤ m) ∧
  (∃ C : Code n q, C.Nodup ∧ Traces C t ∧ allow C ∧ C.length = m)

def bound (t q : Nat) : Nat := max q ((q - 1) + (q - 1) / t)

def FirstShape : Prop :=
  ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ C : Code (t + 1) q,
    C.Nodup → Repeated C → (Traces C t ↔ Single C)

def SecondShape : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : Code (t + 2) q,
    C.Nodup → Repeated C →
      (Traces C t ↔ Single C ∨ ∃ a, ConstantAt C a ∧ SingleOff C a)

def FirstMaximum : Prop :=
  ∀ (t q : Nat), 2 ≤ t → 0 < q → Optimum (t + 1) q t (fun _ => True) (bound t q)

def SecondMaximum : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → Optimum (t + 2) q t (fun _ => True) (bound t q)

def NoConstantMaximum : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 2 ≤ q → Optimum (t + 2) q t NoConstant (bound (t + 1) q)

end ShortTrace
