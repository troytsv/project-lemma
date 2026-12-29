module

public import Lemma041.FBResult
public import Lemma041.TBSharp

@[expose] public section

/-!
Use the same column indices for the extremal examples and the upper bound.
The unrestricted coordinate is the unique element of Unit. The constrained
coordinates are the actual edges. No rate or objective is assumed of a solver.
-/
namespace FreeBalance.Binary

variable {V E : Type*} {n : ℕ}

/-- Two edges set to one must have a common vertex. -/
def condition (P : E → Finset V) (x : E → Bool) : Prop :=
  ∀ e f, e ≠ f → x e = true → x f = true → ∃ v, v ∈ P e ∧ v ∈ P f

def col : Unit ⊕ E ≃ Option E where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun i => match i with
    | none => .inl ()
    | some e => .inr e
  left_inv := by rintro (u | e) <;> rfl
  right_inv := by rintro (_ | e) <;> rfl

def encode (A : Fin n → TestGraph.Row E) : Table n Unit E :=
  fun r i => A r (col i)

def decode (X : Table n Unit E) : Fin n → TestGraph.Row E :=
  fun r i => X r (col.symm i)

/-- Both encodings quantify over all extendible pairs. -/
theorem encoded (P : E → Finset V) (A : Fin n → TestGraph.Row E) :
    Valid (condition P) (encode A) ↔ TestGraph.Valid P A := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rintro i j ne a b ⟨u, hu, hi, hj⟩
    obtain ⟨r, ri, rj⟩ := h.2 (col.symm i) (col.symm j)
      (fun e => ne (col.symm.injective e)) a b
      ⟨fun x => u (col x), hu, by simpa using hi, by simpa using hj⟩
    exact ⟨r, by simpa only [encode, Equiv.apply_symm_apply] using ri,
      by simpa only [encode, Equiv.apply_symm_apply] using rj⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rintro i j ne a b ⟨u, hu, hi, hj⟩
    exact h.2 (col i) (col j) (fun e => ne (col.injective e)) a b
      ⟨fun x => u (col.symm x), hu, by simpa using hi, by simpa using hj⟩

theorem decoded (P : E → Finset V) (X : Table n Unit E) :
    Valid (condition P) X ↔ TestGraph.Valid P (decode X) := by
  have eq : encode (decode X) = X := by
    funext r i
    exact congrArg (X r) (col.symm_apply_apply i)
  have bridge := encoded P (decode X)
  rw [eq] at bridge
  exact bridge

theorem decoded_balance (X : Table n Unit E) :
    Balanced X ↔ TestGraph.Balanced (decode X) := by
  exact ⟨fun h => h (), fun h _ => h⟩

open TestGraph.Bip

abbrev Labels (N : ℕ) := Fin (small N) × Fin (large N)

/-- Attainment and the lower bounds on the identical predicate. In the
last lower bound, balance alone suffices without a common first one. -/
theorem sharp_cost (N : ℕ) (h : 6 ≤ N) :
    (∃ A : Table N Unit (Labels N), Valid (condition (family N)) A ∧
      ∃ D : Table (N + (N - 1) / 3) Unit (Labels N),
        Valid (condition (family N)) D ∧ Retains A D ∧ Standard D ∧ Balanced D) ∧
    ∀ m, ∀ X : Table m Unit (Labels N), Valid (condition (family N)) X →
      N ≤ m ∧ (Balanced X → N + (N - 1) / 3 ≤ m) := by
  obtain ⟨_, _, _, ⟨⟨A, ok⟩, lb⟩, _, fair⟩ := sharp N h
  have hA := (encoded _ A).2 ok
  refine ⟨⟨encode A, hA, full_matrix h hA⟩, ?_⟩
  intro m X hx
  have valid := (decoded _ X).1 hx
  exact ⟨lb m _ valid, fun b => fair m _ valid ((decoded_balance X).1 b)⟩

end FreeBalance.Binary
