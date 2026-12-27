module

public import Lemma034.CoinPlay

@[expose] public section

/- Arbitrary initial heads in the undirected coin game.
Only off-diagonal adjacency is used for toggling. -/

namespace Chomp.Chain
open Box Numbers Series

structure Net where
  n : Nat
  link : Nat → Nat → Prop
  head : Pool
  rev : ∀ {x y}, link x y → link y x

namespace Net
variable {D : Net} {x y : Nat} {W : Pool}

noncomputable def off (D : Net) (x : Nat) :=
  num D.n fun y => y<D.n ∧ x≠y ∧ D.link x y

def loop (D : Net) (x : Nat) := ¬D.head x ↔ D.off x%2=0

def graph (D : Net) : Graph := ⟨D.n,D.loop,D.link⟩

def lit (D : Net) (W : Pool) (x : Nat) := D.graph.degree W x%2=0

theorem edge (hx : x<D.n) (hy : y<D.n) (v : x≠y) :
    D.graph.touching x y ↔ D.link x y := by
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact (h.resolve_left (fun q => v q.1)).2
    · exact D.rev (h.resolve_left (fun q => v q.1.symm)).2
  · intro h
    rcases Nat.lt_or_gt_of_ne v with e|e
    · exact .inl ⟨hy,.inr ⟨e,h⟩⟩
    · exact .inr ⟨hx,.inr ⟨e,D.rev h⟩⟩

theorem initial (h : x<D.n) :
    D.lit D.graph.allVars x ↔ D.head x := by
  let A := fun j => j<D.n ∧ D.graph.touching x j
  let B := fun j => j<D.n ∧ x≠j ∧ D.link x j
  let C := fun j => x=j ∧ D.loop x
  have a : num D.n A=num D.n B+num D.n C := by
    apply around
    · intro j
      constructor
      · rintro ⟨b,c⟩
        by_cases e : x=j
        · subst j
          exact .inr ⟨rfl,c.elim
            (fun q => (q.2.resolve_right (fun l => Nat.lt_irrefl _ l.1)).2)
            (fun q => (q.2.resolve_right (fun l => Nat.lt_irrefl _ l.1)).2)⟩
        exact .inl ⟨b,e,(edge h b e).mp c⟩
      · rintro (⟨b,c,e⟩|⟨rfl,s⟩)
        · exact ⟨b,(edge h b c).mpr e⟩
        exact ⟨h,.inl ⟨h,.inl ⟨rfl,s⟩⟩⟩
    · exact fun _ c l => c.2.1 l.1
  change num D.n A%2=0 ↔ D.head x
  rw [a]
  change (D.off x+num D.n C)%2=0 ↔ _
  by_cases e : D.loop x
  · have q : num D.n C=1 := cardOne h ⟨rfl,e⟩ (fun _ p => p.1.symm)
    rw [q]
    unfold loop at e
    by_cases w : D.head x
    · have k : D.off x%2≠0 := fun s => (e.mpr s) w
      exact iff_of_true (by omega) w
    · have k := e.mp w
      exact iff_of_false (by omega) w
  · rw [show num D.n C=0 from empty (fun _ p => e p.2)]
    unfold loop at e
    by_cases w : D.head x
    · have k : D.off x%2=0 :=
        Classical.byContradiction fun l => e (iff_of_false (fun u => u w) l)
      exact iff_of_true (by omega) w
    · have k : D.off x%2≠0 := fun s => e (iff_of_true w s)
      exact iff_of_false (by omega) w

theorem flip (a : x<D.n) (b : y<D.n) (c : x≠y) (p : W y) :
    D.lit (drop W y) x ↔ (D.lit W x ↔ ¬D.link x y) := by
  let A := fun j => W j ∧ D.graph.touching x j
  let B := fun j => drop W y j ∧ D.graph.touching x j
  have u (j : Nat) : B j ↔ A j ∧ j≠y :=
    ⟨fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩,fun s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩⟩
  change num D.n B%2=0 ↔ (num D.n A%2=0 ↔ _)
  by_cases z : D.link x y
  · have := strip b (A:=A) ⟨p,(edge a b c).mpr z⟩ u
    simp only [z,not_true_eq_false,iff_false]
    omega
  · have q : num D.n B=num D.n A := by
      apply boxeq
      intro j _
      rw [u]
      exact ⟨And.left,fun v => ⟨v,fun t => z ((edge a b c).mp (t ▸ v.2))⟩⟩
    simp only [q,z,not_false_eq_true,iff_true]

end Net
end Chomp.Chain
