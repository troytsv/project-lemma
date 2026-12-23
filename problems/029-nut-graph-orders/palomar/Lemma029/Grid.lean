module

public import Lemma029.Orbits

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

/-- A necessary property of a common-index construction, after any relabeling.
    A fixed label stays in one orbit. A fixed index determines all neighbours
    in the other orbit. No transitivity of a particular subgroup is assumed. -/
def CommonGrid {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (L : Type) (_ : Fintype L) (e : W ≃ Fin k × L),
    (∀ x y, (e x).2 = (e y).2 → ∃ f : G ≃g G, f x = y) ∧
    (∀ u x y, (e x).1 = (e y).1 →
      (¬∃ f : G ≃g G, f u = x) → (¬∃ f : G ≃g G, f u = y) → (G.Adj u x ↔ G.Adj u y))

private theorem countGrid {U L : Type} [Fintype U] [Fintype L] {k : ℕ}
    (e : U ≃ Fin k × L) (f : U → ℕ) (a : Fin k → ℕ) (b : L → ℕ)
    (h : ∀ i j, f (e.symm (i,j)) = a i * b j) :
    ∑ u, f u = (∑ i, a i) * ∑ j, b j := by
  rw [← Equiv.sum_comp e.symm f,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun j _ => h i j)

def sideOf {P Q : Type} : P ⊕ (Q × B) → Fin 2
  | .inl _ => 0
  | .inr _ => 1

private def underlying {P Q : Type} (p : Q) : P ⊕ (Q × B) → Q
  | .inl _ => p
  | .inr (q,_) => q

theorem grid_divides {P Q : Type} [Fintype P] [Fintype Q] [Nonempty B]
    (p : Q) (G : SimpleGraph (P ⊕ (Q × B))) (g : CommonGrid G)
    (keep : ∀ f : G ≃g G, ∀ x, sideOf (f x) = sideOf x)
    (unique : ∀ q t : Q, ∀ w z : B, (∀ i : P, G.Adj (.inl i) (.inr (q,w)) ↔
      G.Adj (.inl i) (.inr (t,z))) → q=t) : Fintype.card Q ∣ Fintype.card P := by
  obtain ⟨k,L,fl,e,fixed,cross⟩ := g
  obtain ⟨b⟩ := ‹Nonempty B›
  let i₀ := (e (.inr (p,b))).1
  let l₀ := (e (.inr (p,b))).2
  let u (i : Fin k) (l : L) := e.symm (i,l)
  have sameColor (i : Fin k) (l : L) : sideOf (u i l) = sideOf (u i₀ l) := by
    obtain ⟨f,h⟩ := fixed (u i l) (u i₀ l) (by simp [u])
    rw [← h,keep]
  have atPair (i : Fin k) : sideOf (u i l₀) = 1 := by
    rw [sameColor]
    simp [u,i₀,l₀,sideOf]
  have eqPair (x y : P ⊕ (Q × B)) (c : sideOf x = 1) (d : sideOf y = 1)
      (ix : (e x).1 = (e y).1) : underlying p x = underlying p y := by
    rcases x with i|⟨q,w⟩ <;> rcases y with j|⟨t,z⟩ <;> simp [sideOf] at c d
    change q = t
    apply unique q t w z
    intro i
    have sep (j : Q) (b' : B) : ¬∃ f : G ≃g G, f (.inl i) = .inr (j,b') := by
      rintro ⟨f,h⟩
      have := keep f (.inl i)
      simp [h,sideOf] at this
    exact cross (.inl i) _ _ ix (sep _ _) (sep _ _)
  let d (c : Fin 2) (l : L) : ℕ := if sideOf (u i₀ l) = c then 1 else 0
  have blocks (c : Fin 2) :
      (∑ x : P ⊕ (Q × B), if sideOf x = c then (1:ℕ) else 0) = k * ∑ l, d c l := by
    have t := countGrid e (fun x => if sideOf x = c then 1 else 0) (fun _ => 1) (d c)
      (fun i j => by change (if sideOf (u i j) = c then (1:ℕ) else 0) = 1 * d c j
                     rw [one_mul,sameColor])
    simpa using t
  have pts := blocks 0
  have pairs := blocks 1
  simp [Fintype.sum_sum_type,sideOf,Fintype.card_prod] at pts pairs
  let matchP (i : Fin k) : ℕ := if underlying p (u i l₀) = p then 1 else 0
  let oneP (x : P ⊕ (Q × B)) : ℕ := if sideOf x = 1 ∧ underlying p x = p then 1 else 0
  have single := countGrid e oneP matchP (d 1) (by
    intro i l
    change oneP (u i l) = matchP i * d 1 l
    by_cases h : sideOf (u i l) = 1
    · have eq := eqPair (u i l) (u i l₀) h (atPair i) (by simp [u])
      simp [oneP,h,eq,matchP,d,← sameColor i l]
    · simp [oneP,h,d,← sameColor i l])
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type] at single
  simp [oneP,sideOf,underlying] at single
  have pos : (∑ l, d 1 l) ≠ 0 := by
    intro z
    rw [z,mul_zero] at single
    exact Fintype.card_ne_zero single
  have e₁ : k = Fintype.card Q * ∑ i, matchP i := by
    apply mul_right_cancel₀ pos
    rw [mul_assoc,← single,pairs]
  exact ⟨(∑ i, matchP i)*(∑ l, d 0 l),by rw [pts,← mul_assoc]; exact congrArg (· * ∑ l, d 0 l) e₁⟩

variable (rule : Rule)

theorem grid_dvd [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (ne : distinct rule A B n r s)
    (g : CommonGrid (graph rule n F H)) : n.choose 2 ∣ n * Fintype.card A := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let p : Pair n := edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
  have eq : (sideOf : V n A B → Fin 2) = color := by funext x;cases x <;> rfl
  have h := grid_divides p (graph rule n F H) g
    (by rw [eq];exact invariant rule hn F H ne) (by
    intro q t w z k
    apply Subtype.ext
    ext i
    exact k (i,a))
  simpa [Fintype.card_prod] using h

end NutInc
