module

public import Lemma029.Reconstruct
public import Lemma029.NoSwap

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}


open Nut19

theorem twicePairs (hn : 1≤n) : (n.choose 2 : ℝ)*2 = n*((n:ℝ)-1) := by
  have e : (n-1+1)*(n-1) = (n-1+1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq (n-1) 1
  rw [show n-1+1=n by omega] at e
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn]
  exact_mod_cast e.symm

theorem byIncidence (d : Rule) [Nonempty A] [Nonempty B] (hn : 5 ≤ n) (F : Good R r)
    (H : Good S s) (bal : balanced d A B n r s) (f : Aut d n F H) (x : V n A B) :
    color (f x) = color x := by
  have u : Fintype.card (Fin n) < Fintype.card (Pair n) := by
    rw [Fintype.card_fin,cardPair]
    have g : (5:ℝ) ≤ n := by exact_mod_cast hn
    have z : (n:ℝ)<n.choose 2 := by nlinarith [twicePairs (show 1≤n by omega)]
    exact_mod_cast z
  have e : (color : V n A B → Fin 2) = sideOf := by funext w; cases w <;> rfl
  rw [e]
  refine noExchange _ (nut d hn F H bal) _ (profileZero d hn F H bal) ?_ ?_ u
    (fun _ _ _ _ => Iff.rfl) ?_ f x
  · intro a; change -(Fintype.card B:ℝ)<0; simp [Fintype.card_pos]
  · exact fun _ => F.pos
  · intro p q b c h
    obtain ⟨a⟩ := ‹Nonempty A›
    apply Subtype.ext
    ext i
    exact h (i,a)

/-- Balance suffices, even when the halves are isomorphic and regular. -/
theorem pointPair (d : Rule) [Nonempty A] [Nonempty B] (hn : 5 ≤ n) (F : Good R r)
    (H : Good S s) (bal : balanced d A B n r s) :
    IsNut (graph d n F H) ∧ HasVertexOrbits (graph d n F H) 2 ∧
      HasEdgeOrbits (graph d n F H) 3 :=
  ⟨nut d hn F H bal,verticesIf d hn F H (byIncidence d hn F H bal),
    edgesIf d hn F H (byIncidence d hn F H bal)⟩

theorem allSymmetries (d : Rule) [Nonempty A] [Nonempty B] (hn : 5 ≤ n) (F : Good R r)
    (H : Good S s) (bal : balanced d A B n r s) (f : Aut d n F H) :
    ∃! z : Equiv.Perm (Fin n) × {u : Equiv.Perm A // preserves R u} ×
        {v : Equiv.Perm B // preserves S v},
      ∀ x, f x = iso d F H z.1 z.2.1.val z.2.2.val z.2.1.property z.2.2.property x :=
  Rigid.fullIf d hn F H (byIncidence d hn F H bal) f

end NutInc
