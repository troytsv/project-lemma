module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Nut19

abbrev V (n : ℕ) := ZMod n × (Fin 3 ⊕ (Fin 4 × Fin 4))

def near {n : ℕ} (i j : ZMod n) : Prop := j = i + 1 ∨ i = j + 1

def rook (a b : Fin 4 × Fin 4) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)

def adj {n : ℕ} (u v : V n) : Prop :=
  match u, v with
  | (i, .inl a), (j, .inl b) => near i j ∧ a ≠ b
  | (i, .inr a), (j, .inr b) => near i j ∧ rook a b
  | (i, .inl _), (j, .inr _) => i = j
  | (i, .inr _), (j, .inl _) => i = j

def graph (n : ℕ) : SimpleGraph (V n) where
  Adj := adj
  symm := by
    constructor
    rintro ⟨i, a | a⟩ ⟨j, b | b⟩
    · simp only [adj, near]; grind
    · exact Eq.symm
    · exact Eq.symm
    · simp only [adj, near, rook]; grind
  loopless := by
    constructor
    rintro ⟨i, a | a⟩
    · simp [adj]
    · simp [adj, rook]

abbrev Aut (n : ℕ) := graph n ≃g graph n

def aut {n : ℕ} (f : Equiv.Perm (ZMod n))
    (hf : ∀ i j, near (f i) (f j) ↔ near i j)
    (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm (Fin 4 × Fin 4))
    (hq : ∀ a b, rook (q a) (q b) ↔ rook a b) : Aut n where
  toEquiv := f.prodCongr (Equiv.sumCongr p q)
  map_rel_iff' := by
    rintro ⟨i, a | a⟩ ⟨j, b | b⟩ <;>
      simp [graph, adj, hf, hq]

def shift {n : ℕ} (k : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := x + k
  invFun x := x - k
  left_inv x := by simp
  right_inv x := by simp

theorem near_shift {n : ℕ} (k i j : ZMod n) :
    near (shift k i) (shift k j) ↔ near i j := by
  simp only [shift, Equiv.coe_fn_mk, near]
  constructor <;> rintro (h | h) <;> [left;right;left;right] <;> linear_combination h

def reflect {n : ℕ} (k : ZMod n) : Equiv.Perm (ZMod n) where
  toFun x := k - x
  invFun x := k - x
  left_inv x := by simp
  right_inv x := by simp

theorem near_reflect {n : ℕ} (k i j : ZMod n) :
    near (reflect k i) (reflect k j) ↔ near i j := by
  simp only [reflect, Equiv.coe_fn_mk, near]
  constructor <;> rintro (h | h) <;> [right;left;right;left] <;> linear_combination h

theorem rook_prod {p q : Equiv.Perm (Fin 4)} (a b : Fin 4 × Fin 4) :
    rook ((p.prodCongr q) a) ((p.prodCongr q) b) ↔ rook a b := by
  simp [rook]

theorem rook_comm (a b : Fin 4 × Fin 4) :
    rook ((Equiv.prodComm _ _) a) ((Equiv.prodComm _ _) b) ↔ rook a b := by
  simp only [rook, Equiv.prodComm_apply]
  tauto

theorem perm_two {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm α, p a = c ∧ p b = d := by
  let f := Equiv.swap a c
  have ha : f a = c := Equiv.swap_apply_left _ _
  have hb : f b ≠ c := fun h => hab (f.injective (ha.trans h.symm))
  refine ⟨f.trans (Equiv.swap (f b) d), ?_, ?_⟩
  · simp [ha, Equiv.swap_apply_of_ne_of_ne hb.symm hcd]
  · simp

theorem rook_two {a b c d : Fin 4 × Fin 4} (hab : rook a b) (hcd : rook c d) :
    ∃ q : Equiv.Perm (Fin 4 × Fin 4),
      (∀ x y, rook (q x) (q y) ↔ rook x y) ∧ q a = c ∧ q b = d := by
  rcases hab with ⟨hab₁, hab₂⟩ | ⟨hab₁, hab₂⟩ <;>
    rcases hcd with ⟨hcd₁, hcd₂⟩ | ⟨hcd₁, hcd₂⟩
  · obtain ⟨q, ha, hb⟩ := perm_two hab₂ hcd₂
    refine ⟨(Equiv.swap a.1 c.1).prodCongr q, rook_prod, ?_, ?_⟩
    · ext <;> simp [ha]
    · ext <;> simp [← hab₁, ← hcd₁, hb]
  · obtain ⟨p, ha, hb⟩ := perm_two hab₂ hcd₁
    refine ⟨(Equiv.prodComm _ _).trans (p.prodCongr (Equiv.swap a.1 c.2)), ?_, ?_, ?_⟩
    · intro x y; rw [Equiv.trans_apply, Equiv.trans_apply, rook_prod, rook_comm]
    · ext <;> simp [ha]
    · ext <;> simp [← hab₁, ← hcd₂, hb]
  · obtain ⟨q, ha, hb⟩ := perm_two hab₁ hcd₂
    refine ⟨(Equiv.prodComm _ _).trans ((Equiv.swap a.2 c.1).prodCongr q), ?_, ?_, ?_⟩
    · intro x y; rw [Equiv.trans_apply, Equiv.trans_apply, rook_prod, rook_comm]
    · ext <;> simp [ha]
    · ext <;> simp [← hab₂, ← hcd₁, hb]
  · obtain ⟨p, ha, hb⟩ := perm_two hab₁ hcd₁
    refine ⟨p.prodCongr (Equiv.swap a.2 c.2), rook_prod, ?_, ?_⟩
    · ext <;> simp [ha]
    · ext <;> simp [← hab₂, ← hcd₂, hb]

theorem near_two {n : ℕ} {i j k l : ZMod n} (hij : near i j) (hkl : near k l) :
    ∃ f : Equiv.Perm (ZMod n),
      (∀ x y, near (f x) (f y) ↔ near x y) ∧ f i = k ∧ f j = l := by
  rcases hij with hij | hij <;> rcases hkl with hkl | hkl
  · refine ⟨shift (k - i), near_shift _, ?_, ?_⟩
    · change i + (k - i) = k; ring
    · change j + (k - i) = l; linear_combination hij - hkl
  · refine ⟨reflect (k + i), near_reflect _, ?_, ?_⟩
    · change k + i - i = k; ring
    · change k + i - j = l; linear_combination -hij + hkl
  · refine ⟨reflect (k + i), near_reflect _, ?_, ?_⟩
    · change k + i - i = k; ring
    · change k + i - j = l; linear_combination hij - hkl
  · refine ⟨shift (k - i), near_shift _, ?_, ?_⟩
    · change i + (k - i) = k; ring
    · change j + (k - i) = l; linear_combination hkl - hij

def color {n : ℕ} (u : V n) : Fin 2 :=
  match u.2 with
  | .inl _ => 0
  | .inr _ => 1

def edgeColor {n : ℕ} (u v : V n) : Fin 3 :=
  ⟨(color u).val + (color v).val, by omega⟩

theorem vertex_trans {n : ℕ} {u v : V n} (h : color u = color v) :
    ∃ f : Aut n, f u = v := by
  rcases u with ⟨i, a | a⟩ <;> rcases v with ⟨j, b | b⟩
  · refine ⟨aut (shift (j - i)) (near_shift _) (Equiv.swap a b) (Equiv.refl _) ?_, ?_⟩
    · exact fun _ _ => Iff.rfl
    · change (i + (j - i), Sum.inl (Equiv.swap a b a)) = (j, Sum.inl b)
      simp
  · simp [color] at h
  · simp [color] at h
  · let q := (Equiv.swap a.1 b.1).prodCongr (Equiv.swap a.2 b.2)
    refine ⟨aut (shift (j - i)) (near_shift _) (Equiv.refl _) q rook_prod, ?_⟩
    change (i + (j - i), Sum.inr (q a)) = (j, Sum.inr b)
    simp [q, Prod.map]

theorem dart_trans {n : ℕ} {u v u' v' : V n} (h : (graph n).Adj u v)
    (h' : (graph n).Adj u' v') (hu : color u = color u') (hv : color v = color v') :
    ∃ f : Aut n, f u = u' ∧ f v = v' := by
  rcases u with ⟨i, a | a⟩ <;> rcases v with ⟨j, b | b⟩ <;>
    rcases u' with ⟨k, c | c⟩ <;> rcases v' with ⟨l, d | d⟩ <;>
    simp [color] at hu hv
  · change near i j ∧ a ≠ b at h
    change near k l ∧ c ≠ d at h'
    obtain ⟨f, hf, hi, hj⟩ := near_two h.1 h'.1
    obtain ⟨p, ha, hb⟩ := perm_two h.2 h'.2
    refine ⟨aut f hf p (Equiv.refl _) (fun _ _ => Iff.rfl), ?_, ?_⟩
    · change (f i, Sum.inl (p a)) = (k, Sum.inl c); rw [hi, ha]
    · change (f j, Sum.inl (p b)) = (l, Sum.inl d); rw [hj, hb]
  · change i = j at h
    change k = l at h'
    subst j l
    let q := (Equiv.swap b.1 d.1).prodCongr (Equiv.swap b.2 d.2)
    refine ⟨aut (shift (k - i)) (near_shift _) (Equiv.swap a c) q rook_prod, ?_, ?_⟩
    · change (i + (k - i), Sum.inl (Equiv.swap a c a)) = (k, Sum.inl c)
      simp
    · change (i + (k - i), Sum.inr (q b)) = (k, Sum.inr d)
      simp [q, Prod.map]
  · change i = j at h
    change k = l at h'
    subst j l
    let q := (Equiv.swap a.1 c.1).prodCongr (Equiv.swap a.2 c.2)
    refine ⟨aut (shift (k - i)) (near_shift _) (Equiv.swap b d) q rook_prod, ?_, ?_⟩
    · change (i + (k - i), Sum.inr (q a)) = (k, Sum.inr c)
      simp [q, Prod.map]
    · change (i + (k - i), Sum.inl (Equiv.swap b d b)) = (k, Sum.inl d)
      simp
  · change near i j ∧ rook a b at h
    change near k l ∧ rook c d at h'
    obtain ⟨f, hf, hi, hj⟩ := near_two h.1 h'.1
    obtain ⟨q, hq, ha, hb⟩ := rook_two h.2 h'.2
    refine ⟨aut f hf (Equiv.refl _) q hq, ?_, ?_⟩
    · change (f i, Sum.inr (q a)) = (k, Sum.inr c); rw [hi, ha]
    · change (f j, Sum.inr (q b)) = (l, Sum.inr d); rw [hj, hb]

theorem edgeColor_eq_iff {n : ℕ} {u v u' v' : V n} :
    edgeColor u v = edgeColor u' v' ↔
      (color u = color u' ∧ color v = color v') ∨ (color u = color v' ∧ color v = color u') := by
  simp only [edgeColor, Fin.ext_iff]
  omega

theorem vertex_orbits_of_invariant {n : ℕ} (H : ∀ (f : Aut n) u, color (f u) = color u) :
    Function.Surjective (color (n := n)) ∧
      ∀ u v, color u = color v ↔ ∃ f : Aut n, f u = v := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨(0, .inl 0), rfl⟩
    · exact ⟨(0, .inr (0, 0)), rfl⟩
  · intro u v
    exact ⟨vertex_trans, fun ⟨f, h⟩ => (H f u).symm.trans (congrArg color h)⟩

def dartColor {n : ℕ} (d : (graph n).Dart) : Fin 3 :=
  edgeColor d.fst d.snd

theorem edge_orbits_of_invariant {n : ℕ} (H : ∀ (f : Aut n) u, color (f u) = color u) :
    Function.Surjective (dartColor (n := n)) ∧
      ∀ d e : (graph n).Dart, dartColor d = dartColor e ↔ ∃ f : Aut n,
        (f d.fst = e.fst ∧ f d.snd = e.snd) ∨ (f d.fst = e.snd ∧ f d.snd = e.fst) := by
  constructor
  · intro i
    fin_cases i
    · refine ⟨⟨((0, .inl 0), (1, .inl 1)), ?_⟩, rfl⟩
      exact ⟨Or.inl (by simp), by decide⟩
    · exact ⟨⟨((0, .inl 0), (0, .inr (0, 0))), rfl⟩, rfl⟩
    · refine ⟨⟨((0, .inr (0, 0)), (1, .inr (0, 1))), ?_⟩, rfl⟩
      exact ⟨Or.inl (by simp), Or.inl ⟨rfl, by decide⟩⟩
  · intro d e
    rw [dartColor, dartColor, edgeColor_eq_iff]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · obtain ⟨f, h₁, h₂⟩ := dart_trans d.adj e.adj hu hv
        exact ⟨f, Or.inl ⟨h₁, h₂⟩⟩
      · obtain ⟨f, h₁, h₂⟩ := dart_trans d.adj e.adj.symm hu hv
        exact ⟨f, Or.inr ⟨h₁, h₂⟩⟩
    · rintro ⟨f, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩
      · exact Or.inl ⟨(H f _).symm.trans (congrArg color h₁), (H f _).symm.trans (congrArg color h₂)⟩
      · exact Or.inr ⟨(H f _).symm.trans (congrArg color h₁), (H f _).symm.trans (congrArg color h₂)⟩

section Edges

open scoped Sym2

def edgeClass {n : ℕ} (e : (graph n).edgeSet) : Fin 3 :=
  Sym2.lift ⟨edgeColor, fun u v => Fin.ext (Nat.add_comm (color u).val (color v).val)⟩ e.val

theorem undirected_edge_orbits_of_invariant {n : ℕ}
    (H : ∀ (f : Aut n) u, color (f u) = color u) :
    Function.Surjective (edgeClass (n := n)) ∧
      ∀ d e : (graph n).edgeSet, edgeClass d = edgeClass e ↔
        ∃ f : Aut n, f.mapEdgeSet d = e := by
  obtain ⟨hs, hc⟩ := edge_orbits_of_invariant H
  constructor
  · intro i
    obtain ⟨⟨⟨u, v⟩, h⟩, hi⟩ := hs i
    exact ⟨⟨s(u, v), h⟩, hi⟩
  · rintro ⟨d, hd⟩ ⟨e, he⟩
    induction d using Sym2.inductionOn with
    | _ u v =>
      induction e using Sym2.inductionOn with
      | _ u' v' =>
        have hd' : (graph n).Adj u v := hd
        have he' : (graph n).Adj u' v' := he
        rw [show edgeClass ⟨s(u, v), hd⟩ = dartColor ⟨(u, v), hd'⟩ from rfl,
            show edgeClass ⟨s(u', v'), he⟩ = dartColor ⟨(u', v'), he'⟩ from rfl, hc]
        apply exists_congr
        intro f
        change (f u = u' ∧ f v = v') ∨ (f u = v' ∧ f v = u') ↔
          (⟨s(f u, f v), _⟩ : (graph n).edgeSet) = ⟨s(u', v'), he⟩
        exact (Subtype.ext_iff.trans (Sym2.eq.trans Sym2.rel_iff)).symm

end Edges

def sameBaseEquiv {n : ℕ} (i : ZMod n) (α : Type*) :
    {x : ZMod n × α // i = x.1} ≃ α where
  toFun x := x.val.2
  invFun a := ⟨(i, a), rfl⟩
  left_inv := by rintro ⟨⟨j, a⟩, h⟩; cases h; rfl
  right_inv _ := rfl

def neighborsSplit {n : ℕ} (u : V n) :
    (graph n).neighborSet u ≃
      {x : ZMod n × Fin 3 // adj u (x.1, .inl x.2)} ⊕
      {x : ZMod n × (Fin 4 × Fin 4) // adj u (x.1, .inr x.2)} :=
  ((Equiv.prodSumDistrib _ _ _).subtypeEquiv
    (q := fun x => match x with
      | Sum.inl y => adj u (y.1, .inl y.2)
      | Sum.inr y => adj u (y.1, .inr y.2))
    (by rintro ⟨i, a | a⟩ <;> rfl)).trans Equiv.subtypeSum

theorem near_card {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) :
    Nat.card {j : ZMod n // near i j} = 2 := by
  have hne : i + 1 ≠ i - 1 := by
    intro h
    have h' : (-1 : ZMod n) = 1 := by linear_combination -h
    have := ZMod.neg_one_eq_one_iff.mp h'
    omega
  let f : Bool → {j : ZMod n // near i j} :=
    fun b => if b then ⟨i + 1, Or.inl rfl⟩ else ⟨i - 1, Or.inr (by ring)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      cases b <;> cases c <;> try rfl
      · exact False.elim (hne ((congrArg Subtype.val h).symm))
      · exact False.elim (hne (congrArg Subtype.val h))
    · rintro ⟨j, h | h⟩
      · exact ⟨true, Subtype.ext h.symm⟩
      · have hj : i - 1 = j := by linear_combination h
        exact ⟨false, Subtype.ext hj⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  rw [Nat.card_eq_fintype_card]
  decide

theorem neighbor_counts {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : V n) :
    Nat.card ((graph n).neighborSet u) = if color u = 0 then 20 else 15 := by
  rcases u with ⟨i, a | a⟩
  · let e := (neighborsSplit (i, Sum.inl a)).trans
      (Equiv.sumCongr Equiv.subtypeProdEquivProd (sameBaseEquiv i (Fin 4 × Fin 4)))
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, near_card hn]
    have ha : Nat.card {b : Fin 3 // a ≠ b} = 2 := by
      fin_cases a <;> rw [Nat.card_eq_fintype_card] <;> decide
    rw [ha]
    simp [color, Nat.card_eq_fintype_card]
  · let e := (neighborsSplit (i, Sum.inr a)).trans
      (Equiv.sumCongr (sameBaseEquiv i (Fin 3)) Equiv.subtypeProdEquivProd)
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, near_card hn]
    have ha : Nat.card {b : Fin 4 × Fin 4 // rook a b} = 6 := by
      rcases a with ⟨a₁, a₂⟩
      let _ (b : Fin 4 × Fin 4) : Decidable (rook (a₁, a₂) b) :=
        inferInstanceAs (Decidable ((_ = _ ∧ _ ≠ _) ∨ (_ ≠ _ ∧ _ = _)))
      fin_cases a₁ <;> fin_cases a₂ <;> rw [Nat.card_eq_fintype_card] <;> decide
    rw [ha]
    simp [color, Nat.card_eq_fintype_card]

theorem color_invariant {n : ℕ} (hn : 3 ≤ n) (f : Aut n) (u : V n) :
    color (f u) = color u := by
  let _ : NeZero n := ⟨by omega⟩
  have heq := Nat.card_congr (f.mapNeighborSet u)
  rw [neighbor_counts hn, neighbor_counts hn] at heq
  revert heq
  generalize color u = a
  generalize color (f u) = b
  fin_cases a <;> fin_cases b <;> decide

theorem vertex_orbits {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (color (n := n)) ∧
      ∀ u v, color u = color v ↔ ∃ f : Aut n, f u = v :=
  vertex_orbits_of_invariant (color_invariant hn)

theorem edge_orbits {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (edgeClass (n := n)) ∧
      ∀ d e : (graph n).edgeSet, edgeClass d = edgeClass e ↔
        ∃ f : Aut n, f.mapEdgeSet d = e :=
  undirected_edge_orbits_of_invariant (color_invariant hn)

end Nut19
