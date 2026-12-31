import PackingDesign

namespace SparsePacking.PackingClient

universe u

/- Independently restate the supplied interfaces. -/
example {α : Type u} [DecidableEq α] {t : Nat} {E : Rows α} {B : List α}
    (u : Uniform t E) (c : Column t E B) :
    ∃ F : Rows α, Uniform t F ∧ ∀ I : List α, I.Nodup → I.length ≤ t →
      degree E I = degree F I + (if I ⊆ B then t + 1 - I.length else 0) :=
  take_column u c

example {α : Type u} [DecidableEq α] {t m : Nat} {E : Rows α}
    (p : Profile t m E) (small : m < t) :
    ∃ L, Realizes t m E L :=
  decompose p small

/- The caller supplies just weights on the original t-sets and the prefix.
   Expand the load and block conditions to make all of them visible. -/
example {α : Type u} [DecidableEq α] {t m : Nat} {D : Rows α} {old : List (List α)}
    (u : ∀ r ∈ D, r.1.Nodup ∧ r.1.length = t)
    (d : ∀ I : List α, I.Nodup → I.length ≤ t → t + 1 - I.length ∣ degree D I)
    (unit : ∀ T : List α, T.Nodup → T.length = t → degree D T = 1)
    (mass : degree D [] = (t+1) * (old.length + m))
    (valid : ∀ B ∈ old, B.Nodup ∧ B.length = t+1)
    (pack : ∀ T : List α, T.Nodup → T.length = t →
      degree (old.map fun B => (B, 1)) T ≤ 1)
    (small : m < t) :
    ∃ added : List (List α), added.length = m ∧
      (old ++ added).length = old.length + m ∧
      (∀ B ∈ old ++ added, B.Nodup ∧ B.length = t+1) ∧
      ∀ T : List α, T.Nodup → T.length = t →
        degree ((old ++ added).map fun B => (B, 1)) T = 1 :=
  complete_packing (t := t) (m := m) (D := D) (old := old) u d unit mass valid pack small

inductive Point where
  | a | b | c | d | e | f | g
  deriving DecidableEq

open Point

def table : Rows Point :=
  [([a,b],1), ([a,c],1), ([a,d],1), ([a,e],1), ([a,f],1), ([a,g],1),
   ([b,c],1), ([b,d],1), ([b,e],1), ([b,f],1), ([b,g],1),
   ([c,d],1), ([c,e],1), ([c,f],1), ([c,g],1),
   ([d,e],1), ([d,f],1), ([d,g],1), ([e,f],1), ([e,g],1), ([f,g],1)]

def six : List (List Point) :=
  [[a,d,g], [b,e,g], [c,f,g], [a,b,c], [a,e,f], [d,b,f]]

def five : List (List Point) :=
  [[a,d,g], [b,e,g], [c,f,g], [a,c,e], [b,d,f]]

private theorem on_pairs (p : List Point → Prop)
    (test : ∀ x y : Point, [x,y].Nodup → p [x,y]) :
    ∀ T : List Point, T.Nodup → T.length = 2 → p T := by
  intro T nd len
  cases T with
  | nil => cases len
  | cons x T =>
    cases T with
    | nil => cases len
    | cons y T =>
      have h : T = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at len
        omega)
      subst T
      exact test x y nd

theorem table_uniform : Uniform 2 table := by
  unfold Uniform
  decide

theorem table_divisible : Divisible 2 table := by
  intro I _ len
  cases I with
  | nil => decide
  | cons x I =>
    cases I with
    | nil => cases x <;> decide
    | cons y I =>
      have one : 2 + 1 - (x :: y :: I).length = 1 := by
        simp only [List.length_cons] at len ⊢
        omega
      rw [one]
      exact Nat.one_dvd _

theorem table_unit : ∀ T : List Point, T.Nodup → T.length = 2 → degree table T = 1 := by
  apply on_pairs (fun T => degree table T = 1)
  intro x y
  cases x <;> cases y <;> decide

theorem six_packs : ∀ T : List Point, T.Nodup → T.length = 2 → packingLoad six T ≤ 1 := by
  apply on_pairs (fun T => packingLoad six T ≤ 1)
  intro x y
  cases x <;> cases y <;> decide

/-- Exercise the actual theorem on six old blocks. -/
theorem add_one : ∃ added : List (List Point), added.length = 1 ∧
    (six ++ added).length = 7 ∧
    (∀ B ∈ six ++ added, B.Nodup ∧ B.length = 3) ∧
    ∀ T : List Point, T.Nodup → T.length = 2 → packingLoad (six ++ added) T = 1 :=
  complete_packing (old := six) (m := 1) table_uniform table_divisible table_unit
    (by decide) (by decide) six_packs (by decide)

/-- Direct independent witness with its pair incidences checked in both orders. -/
theorem literal_fill : Realizes 2 7 table (six ++ [[d,e,c]]) := by
  refine ⟨by decide, by decide, ?_⟩
  intro T hT len
  have hit : ∀ I : List Point, I.Nodup → I.length = 2 →
      packingLoad (six ++ [[d,e,c]]) I = 1 := by
    apply on_pairs (fun I => packingLoad (six ++ [[d,e,c]]) I = 1)
    intro x y
    cases x <;> cases y <;> decide
  exact (table_unit T hT len).trans (hit T hT len).symm

/-- All the hypotheses except strictness also hold for the five-block prefix. -/
theorem five_inputs : Uniform 2 table ∧ Divisible 2 table ∧
    (∀ T : List Point, T.Nodup → T.length = 2 → degree table T = 1) ∧
    degree table [] = (2+1) * (five.length + 2) ∧
    (∀ B ∈ five, B.Nodup ∧ B.length = 2+1) ∧
    (∀ T : List Point, T.Nodup → T.length = 2 → packingLoad five T ≤ 1) := by
  refine ⟨table_uniform, table_divisible, table_unit, by decide, by decide, ?_⟩
  apply on_pairs (fun T => packingLoad five T ≤ 1)
  intro x y
  cases x <;> cases y <;> decide

/-- Six old records alone are insufficient. Reversing a block does not
    free any of its pairs, even though the records are different lists. -/
theorem reversed_repeat :
    (five ++ [[g,d,a]]).length = six.length ∧
    (∀ B ∈ five ++ [[g,d,a]], B.Nodup ∧ B.length = 3) ∧
    packingLoad (five ++ [[g,d,a]]) [a,g] = 2 := by decide

private def side : Point → Bool
  | a | c | e | g => true
  | _ => false

private theorem already_used (x y : Point) :
    x ≠ y → side x = side y → packingLoad five [x,y] = 1 := by
  cases x <;> cases y <;> decide

/- The uncovered pairs are ab, bc, cd, de, ef, fa. Every new three-set
   has two labels on the same side, and the five blocks already use them. -/
private theorem no_first (B : List Point) (nd : B.Nodup) (len : B.length = 3)
    (rest : List (List Point))
    (unit : ∀ T : List Point, T.Nodup → T.length = 2 →
      packingLoad (five ++ (B :: rest)) T = 1) : False := by
  have diff (x y : Point) (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) : side x ≠ side y := by
    intro same
    have sub : [x,y] ⊆ B := List.cons_subset.mpr ⟨hx,
      List.cons_subset.mpr ⟨hy, List.nil_subset B⟩⟩
    have hit := unit [x,y] (by simp [ne]) rfl
    rw [packingLoad_append, packingLoad_cons, ite_eq_left sub, already_used x y ne same] at hit
    omega
  cases B with
  | nil => cases len
  | cons x B =>
    cases B with
    | nil => cases len
    | cons y B =>
      cases B with
      | nil => cases len
      | cons z B =>
        have h : B = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at len
          omega)
        subst B
        have hx := (List.nodup_cons.mp nd).1
        have hy := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
        have xy := diff x y (by simp) (by simp) (fun e => hx (by simp [e]))
        have xz := diff x z (by simp) (by simp) (fun e => hx (by simp [e]))
        have yz := diff y z (by simp) (by simp) (fun e => hy (by simp [e]))
        have same : side x = side y ∨ side x = side z ∨ side y = side z := by
          cases side x <;> cases side y <;> cases side z <;> decide
        exact same.elim xy (fun h' => h'.elim xz yz)

/-- Even the weaker conclusion without the total length is impossible for m=t=2. -/
theorem equality_fails : ¬ ∃ added : List (List Point), added.length = 2 ∧
    (∀ B ∈ five ++ added, B.Nodup ∧ B.length = 3) ∧
    ∀ T : List Point, T.Nodup → T.length = 2 → packingLoad (five ++ added) T = 1 := by
  rintro ⟨added, len, valid, unit⟩
  cases added with
  | nil => cases len
  | cons B rest =>
    have h := valid B (List.mem_append.mpr (Or.inr List.mem_cons_self))
    exact no_first B h.1 h.2 rest unit

#print axioms SparsePacking.complete_prescribed
#print axioms SparsePacking.complete_packing
#print axioms add_one
#print axioms literal_fill
#print axioms five_inputs
#print axioms equality_fails

end SparsePacking.PackingClient
