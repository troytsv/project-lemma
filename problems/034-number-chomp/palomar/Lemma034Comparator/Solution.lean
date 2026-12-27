module

public import Lemma034.Reduction

@[expose] public section

/-- Number Chomp, Theorem 1. One encoder works at every even multiplicity
at least 80 J. Its canonical word has the displayed length bound and is
produced by a single program of polynomial total charge. -/
theorem Lemma034Comparator.reduction :
    ∃ E : Chomp.Chain.Arena → Nat → List Bool,
      let canonical := fun K : Chomp.Chain.Arena => E K (80 * Chomp.Loom.unitSize K.n K.m)
      (∀ (K : Chomp.Chain.Arena) (m : Nat), m % 2 = 0 → 80 * Chomp.Loom.unitSize K.n K.m ≤ m → (
        let w := E K m;
        let S := Chomp.Loom.decodeTable w;
        Chomp.Numbers.Numerical S m ∧ w.length = m + 54 * Chomp.Loom.unitSize K.n K.m ∧ m < w.length ∧
        w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
        K.kayles K.n (fun i => i < K.n)) ∧ (Chomp.Actual.starts S m ↔ K.kayles K.n (fun i => i < K.n)))) ∧
      (∀ K : Chomp.Chain.Arena, (canonical K).length=134*Chomp.Loom.unitSize K.n K.m ∧
        (canonical K).length≤134*Chomp.Loom.polynomial K.n K.m) ∧
      (∃ t p, Chomp.Loom.Cost.Program (fun a : Chomp.Loom.Cost.Input => canonical a.arena) t
        ∧ Chomp.Loom.Cost.Polynomial p ∧ ∀ a : Chomp.Loom.Cost.Input, (
        let w := canonical a.arena;
        let S := Chomp.Loom.decodeTable w;
        let m := 80 * Chomp.Loom.unitSize a.vertices a.edges.length;
        Chomp.Loom.Cost.bill (fun g : Chomp.Loom.Cost.Input => canonical g.arena) t a ≤ p
        (a.vertices + a.edges.length) ∧ Chomp.Numbers.Numerical S m ∧ m % 2 = 0 ∧ m < w.length ∧
        w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
        a.arena.kayles a.vertices (fun i => i < a.vertices)) ∧ (Chomp.Actual.starts S m ↔ a.arena.kayles
        a.vertices (fun i => i < a.vertices)))) := by
  exact ⟨Chomp.Loom.tableOf, Chomp.Loom.gap_reduction, Chomp.Loom.table_size,
    Chomp.Loom.Cost.encoded_reduction⟩
