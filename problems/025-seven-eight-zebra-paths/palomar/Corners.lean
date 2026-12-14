module

public import Readback

@[expose] public section

namespace Corners
open Zebra Finset Splice

/-- A degree-two odd square adjacent to the hub consumes a hub incidence
    whenever it occurs internally. Count centred triples with distinct middle positions by their
    middle squares and by the two possible incidences at each hub. -/
theorem count {n m k : ℕ} {f : Fin m → Cell 7 n} (p : IsPath Move f)
    (R H : Finset (Cell 7 n))
    (key : ∀ x y z : Cell 7 n, col y = 1 → Move y x → Move y z → x ≠ z →
      y ∈ R ∨ x ∈ H ∨ z ∈ H)
    (d : ℕ) (lo : 1 ≤ d) (hi : 2*k+d ≤ m)
    (odd : ∀ i : Fin k, col (f ⟨2*i.val+d,by omega⟩) = 1) :
    k ≤ R.card + 2*H.card := by
  let a : Fin k → Fin m := fun i => ⟨2*i.val+d-1,by omega⟩
  let b : Fin k → Fin m := fun i => ⟨2*i.val+d,by omega⟩
  let c : Fin k → Fin m := fun i => ⟨2*i.val+d+1,by omega⟩
  let A := univ.filter (fun i => f (a i) ∈ H)
  let B := univ.filter (fun i => f (b i) ∈ R)
  let C := univ.filter (fun i => f (c i) ∈ H)
  have bound (g : Fin k → Fin m) (inj : Function.Injective g) (T : Finset (Cell 7 n)) :
      (univ.filter (fun i => f (g i) ∈ T)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => f (g i))
    · exact fun _ h => (mem_filter.mp h).2
    · exact (p.1.comp inj).injOn
  have x : A.card ≤ H.card := bound a (by
    intro i j h; apply Fin.ext; have u := congrArg Fin.val h; simp only [a] at u; omega) _
  have y : B.card ≤ R.card := bound b (by
    intro i j h; apply Fin.ext; have u := congrArg Fin.val h; simp only [b] at u; omega) _
  have z : C.card ≤ H.card := bound c (by
    intro i j h; apply Fin.ext; have u := congrArg Fin.val h; simp only [c] at u; omega) _
  have sub : univ ⊆ B ∪ (A ∪ C) := by
    intro i _
    have e1 := p.2 (a i) (b i) (by simp only [a,b]; omega)
    have e2 := p.2 (b i) (c i) rfl
    have ne : f (a i) ≠ f (c i) := by
      intro h
      have u := congrArg Fin.val (p.1 h)
      simp only [a,c] at u
      omega
    simp only [A,B,C,mem_union,mem_filter,mem_univ,true_and]
    exact key _ _ _ (odd i) (move_symm e1) e2 ne
  have u := card_le_card sub
  rw [card_univ,Fintype.card_fin] at u
  have v := card_union_le B (A ∪ C)
  have w := card_union_le A C
  omega
end Corners

