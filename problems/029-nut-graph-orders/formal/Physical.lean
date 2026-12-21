import Exclusion

noncomputable section
open Classical
namespace NutInc.Article

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}
variable (d : Rule) (F : Good R r) (H : Good S s)

theorem physical :
    (∀ (i j : Fin n) (a b : A),
      (graph d n F H).Adj (.inl (i,a)) (.inl (j,b)) ↔ i ≠ j ∧ R a b) ∧
    (∀ (p q : Pair n) (u v : B),
      (graph d n F H).Adj (.inr (p,u)) (.inr (q,v)) ↔
        (match d with
        | .meet => p ≠ q ∧ ∃ i, i ∈ p.val ∧ i ∈ q.val
        | .disj => ¬∃ i, i ∈ p.val ∧ i ∈ q.val) ∧ S u v) ∧
    (∀ i a p b, (graph d n F H).Adj (.inl (i,a)) (.inr (p,b)) ↔ i ∈ p.val) := by
  cases d <;> exact ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem sizes (hn : 5 ≤ n) :
    Fintype.card (V n A B) = n*Fintype.card A + n.choose 2*Fintype.card B ∧
    (∀ i a, degree (graph d n F H) (.inl (i,a)) = (n-1:ℝ)*(r+Fintype.card B)) ∧
    (∀ p b, degree (graph d n F H) (.inr (p,b)) = 2*Fintype.card A + d.val n*s) := by
  refine ⟨?_,degPoint d F H,degPair d hn F H⟩
  simp [V,Fintype.card_prod,Fintype.card_sum]

variable [Nonempty A] [Nonempty B]

theorem exactProfile (hn : 5 ≤ n) (bal : balanced d A B n r s)
    (f : V n A B → ℝ) : Nut19.InAdjKernel (graph d n F H) f ↔
    ∃ c : ℝ, (∀ i a, f (.inl (i,a)) = -c*Fintype.card B) ∧ (∀ p b, f (.inr (p,b)) = c*r) := by
  constructor
  · intro h
    obtain ⟨c,e⟩ := uniqueProfile d hn F H f h
    refine ⟨c,?_,?_⟩
    · intro i a; rw [e]; change c * (-(Fintype.card B:ℝ)) = _; ring
    · exact fun _ _ => e _
  rintro ⟨c,x,y⟩ w
  have e : f = fun v => c * profile n A B r v := by
    funext v
    rcases v with ⟨i,a⟩|⟨p,b⟩
    · rw [x]; change _ = c * (-(Fintype.card B:ℝ)); ring
    · exact y _ _
  change row (graph d n F H).Adj f w = 0
  rw [e,factor]
  exact mul_eq_zero_of_right _ (profileZero d hn F H bal w)

theorem divisor (hn : 5 ≤ n) (bal : balanced d A B n r s)
    (presentation : Scheme.Presents (graph d n F H)) :
    n.choose 2 ∣ n * Fintype.card A := by
  have g := (Scheme.necessary _ (pointPair d hn F H bal).2.1 presentation).1
  obtain ⟨a⟩ := ‹Nonempty A›
  let p : Pair n := edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
  have eq : (sideOf : V n A B → Fin 2) = color := by funext x; cases x <;> rfl
  have h := grid_divides p (graph d n F H) g
    (by rw [eq]; exact byIncidence d hn F H bal) (by
    intro q t w z k
    apply Subtype.ext
    ext i
    exact k (i,a))
  simpa [Fintype.card_prod] using h

/-- Divisibility for either invariant side of any relabelled orbital presentation.
    Vertices in different right blocks must have different left neighbourhoods. -/
theorem orbitalDivisor {L J U : Type} [Fintype L] [Fintype J] [Fintype U]
    [Nonempty J] [Nonempty U] (G : SimpleGraph (L ⊕ (J × U)))
    (fixed : ∀ σ : G ≃g G, ∀ x, sideOf (σ x) = sideOf x)
    (distinctBlocks : ∀ a b : J, ∀ u v : U,
      (∀ i : L, G.Adj (.inl i) (.inr (a,u)) ↔ G.Adj (.inl i) (.inr (b,v))) → a=b)
    (presentation : Scheme.Presents G) : Fintype.card J ∣ Fintype.card L := by
  obtain ⟨index⟩ := ‹Nonempty J›
  obtain ⟨k,m,t,a,z,h⟩ := presentation
  exact grid_divides index G (Scheme.grid G a z h) fixed distinctBlocks

end NutInc.Article
