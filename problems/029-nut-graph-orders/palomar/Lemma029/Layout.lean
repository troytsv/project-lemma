module

public import Lemma029.Outside

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

open Nut19

/-- An orbital containing a diagonal pair contains no off-diagonal pair. -/
def mask {U : Type} (R : Rel U) :=
  (∀ i j, R i j → R j i) ∧ ((∀ i, ¬R i i) ∨ ∀ i j, R i j → i=j)

def tensorAt {U : Type} (N : ℕ) (R : Rel U) :=
  ∃ (k a : ℕ) (e : U ≃ Fin k × Fin a) (D : Rel (Fin k)) (S : Rel (Fin a)),
    1 < k ∧ k ∣ N ∧ mask D ∧ mask S ∧ ∀ x y, R x y ↔ times D S (e x) (e y)

/-- Necessary conditions for a graph with two vertex orbits to be a product
    as in Construction 3.3. The factors may even vary with the orbit. -/
def ProductLayout {W : Type} [Fintype W] (G : SimpleGraph W) :=
  CommonGrid G ∧ ∀ (U : Type) (_ : Fintype U) (f : U → W) (u : U), Function.Injective f →
    (∀ w, (∃ g : G ≃g G, g (f u) = w) ↔ ∃ i, f i = w) →
    tensorAt (Fintype.card W) (fun i j => G.Adj (f i) (f j))

def Beyond (n : ℕ) : Prop :=
  ∃ (W : Type) (fin : Fintype W), @Fintype.card W fin = n ∧
    ∃ G : SimpleGraph W, @IsNut W fin G ∧ HasVertexOrbits G 2 ∧ HasEdgeOrbits G 3 ∧ ¬ProductLayout G

theorem Outside.beyond {n : ℕ} (h : Outside n) : Beyond n := by
  obtain ⟨W,u,c,G,g,x,y,t⟩ := h
  exact ⟨W,u,c,G,g,x,y,fun e => t e.1⟩

theorem Beyond.valid {n : ℕ} (h : Beyond n) : ExistsNutOfOrder n := by
  obtain ⟨W,u,c,G,g,x,y,_⟩ := h
  exact ⟨W,u,c,G,g,x,y⟩

namespace Layout
def mass {U : Type} [Fintype U] (R : Rel U) := ∑ x, ∑ y, if R x y then 1 else (0:ℕ)

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem transport {R : Rel X} {S : Rel Y} (e : X ≃ Y) (h : ∀ x y, R x y ↔ S (e x) (e y)) :
    mass R = mass S := by
  unfold mass
  apply Fintype.sum_equiv e
  intro i; apply Fintype.sum_equiv e
  intro j; simp [h]

theorem prod (R : Rel X) (S : Rel Y) : mass (times R S) = mass R * mass S := by
  simp only [mass,times,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases e : R i k <;> simp [e]

theorem reg {R : Rel X} {r : ℕ} (h : regular R r) : mass R = Fintype.card X*r := by
  have e (i : X) : (∑ j, if R i j then 1 else (0:ℕ)) = r := by
    have c : (((∑ j, if R i j then 1 else 0):ℕ):ℝ) = r := by
      rw [← h i,Nat.cast_sum]
      apply sum_congr rfl
      intro j _; by_cases u : R i j <;> simp [u]
    exact_mod_cast c
  simp [mass,e]

variable {n : ℕ}
theorem leSq (R : Rel (Fin n)) : mass R ≤ n*n := by
  have e : n*n = ∑ _ : Fin n, ∑ _ : Fin n, (1:ℕ) := by simp
  rw [e]
  exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => by split <;> decide))

theorem parity {R : Rel (Fin n)} (h : mask R) : Even (mass R) ∨ mass R ≤ n := by
  rcases h with ⟨s,loop|diag⟩
  · left
    refine ⟨∑ i, ∑ j, if i<j ∧ R i j then 1 else (0:ℕ),?_⟩
    conv_rhs => rhs; rw [sum_comm]
    rw [mass,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have e : R j i ↔ R i j := ⟨s _ _,s _ _⟩
    rcases lt_trichotomy i j with t|rfl|t
    · simp [t,t.not_gt]
    · simp [loop]
    · simp [t,t.not_gt,e]
  · right
    have e : n = ∑ i : Fin n, ∑ j, if i=j then 1 else (0:ℕ) := by simp
    conv_rhs => rw [e]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases m : R i j
    · rw [ite_eq_left m,ite_eq_left (diag i j m)]
    · simp [m]

theorem noTensor {R : Rel X} (c : Fintype.card X = 619*103) (h : regular R 1854) :
    ¬tensorAt 119467 R := by
  rintro ⟨k,a,e,D,S,lo,d,p,t,s⟩
  have v : Fintype.card X = k*a := by simpa [Fintype.card_prod] using Fintype.card_congr e
  have g : k ∣ Nat.gcd 119467 (619*103) := Nat.dvd_gcd d ⟨a,c.symm.trans v⟩
  rw [show Nat.gcd 119467 (619*103) = 619 by decide] at g
  have eq := ((show Nat.Prime 619 by norm_num).eq_one_or_self_of_dvd _ g).resolve_left lo.ne'
  subst k
  have eq' : a=103 := by omega
  subst a
  have num : mass D * mass S = 619*103*1854 := by
    rw [← prod,← transport e s,reg (r:=1854) (by rw [Nat.cast_ofNat];exact h),c]
  rcases parity p with l|l
  · rcases parity t with r|r
    · obtain ⟨u,hu⟩ := l
      obtain ⟨w,hw⟩ := r
      have dv : 4 ∣ 619*103*1854 := ⟨u*w,by rw [← num,hu,hw];ring⟩
      exact (by decide : ¬4 ∣ 619*103*1854) dv
    · have := Nat.mul_le_mul (leSq D) r
      omega
  · have := Nat.mul_le_mul l (leSq S)
    omega

end Layout
end NutInc
