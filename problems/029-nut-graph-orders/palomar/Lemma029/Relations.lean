module

public import Lemma029.Specification
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

abbrev Rel (A : Type) := A → A → Prop
variable {A B : Type} {R : Rel A} {S : Rel B}

def preserves (R : Rel A) (p : Equiv.Perm A) : Prop := ∀ i j, R (p i) (p j) ↔ R i j

def arcs (R : Rel A) : Prop :=
  ∀ {i j k l}, R i j → R k l → ∃ p : Equiv.Perm A, preserves R p ∧ p i = k ∧ p j = l

def times (R : Rel A) (S : Rel B) : Rel (A × B) :=
  fun u v => R u.1 v.1 ∧ S u.2 v.2

def clique (A : Type) : Rel A := fun i j => i ≠ j

variable [Fintype A] [Fintype B] {r s : ℝ}

def row (R : Rel A) (f : A → ℝ) (i : A) : ℝ := ∑ j, if R i j then f j else 0

def regular (R : Rel A) (r : ℝ) := ∀ i, row R (fun _ => 1) i = r

def faithful (R : Rel A) := ∀ f : A → ℝ, (∀ i, row R f i = 0) → ∀ i, f i = 0

structure Good (R : Rel A) (r : ℝ) : Prop where
  sym : ∀ ⦃i j⦄, R i j → R j i
  pos : 0 < r
  act : arcs R
  reg : regular R r
  inj : faithful R

theorem constRow (h : regular R r) (c : ℝ) (i : A) : row R (fun _ => c) i = r*c := by
  rw [← h i]
  simp only [row,Finset.sum_mul,ite_mul,zero_mul,one_mul]

theorem subRow (R : Rel A) (f g : A → ℝ) (i : A) :
    row R (fun x => f x - g x) i = row R f i - row R g i := by
  simp only [row,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem eqRow (h : faithful R) {f g : A → ℝ} (e : ∀ i, row R f i = row R g i) :
    ∀ i, f i = g i := by
  intro i; apply sub_eq_zero.mp
  exact h (fun x => f x - g x) (fun j => by rw [subRow,e,sub_self]) i

theorem Good.neighbor (h : Good R r) (i : A) : ∃ j, R i j := by
  by_contra! hn
  have z := h.reg i
  simp [row,hn] at z
  exact (ne_of_lt h.pos) z

theorem Good.trans (h : Good R r) (i j : A) : ∃ p, preserves R p ∧ p i = j := by
  obtain ⟨k,hk⟩ := h.neighbor i
  obtain ⟨l,hl⟩ := h.neighbor j
  obtain ⟨p,hp,hi,_⟩ := h.act hk hl
  exact ⟨p,hp,hi⟩

theorem prodRow (R : Rel A) (S : Rel B) (f : A × B → ℝ) (i : A) (a : B) :
    row (times R S) f (i,a) = row R (fun j => row S (fun b => f (j,b)) a) i := by
  simp only [row,times,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases h : R i j <;> simp [h]

theorem Good.timesGood (h : Good R r) (k : Good S s) : Good (times R S) (r*s) := by
  refine ⟨fun _ _ e => ⟨h.sym e.1,k.sym e.2⟩,mul_pos h.pos k.pos,?_,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨l,c⟩ ⟨m,d⟩ ⟨ij,ab⟩ ⟨lm,cd⟩
    obtain ⟨p,hp,pi,pj⟩ := h.act ij lm
    obtain ⟨q,hq,qa,qb⟩ := k.act ab cd
    refine ⟨p.prodCongr q,?_,?_,?_⟩
    · intro x y; exact and_congr (hp _ _) (hq _ _)
    · exact Prod.ext pi qa
    · exact Prod.ext pj qb
  · rintro ⟨i,a⟩
    rw [prodRow]
    simp only [k.reg a]
    exact constRow h.reg s i
  · intro f z
    rintro ⟨i,a⟩
    apply k.inj (fun b => f (i,b)) _ a
    intro b
    apply h.inj (fun j => row S (fun c => f (j,c)) b) _ i
    intro j; rw [← prodRow]; exact z (j,b)

theorem diagGood (A : Type) [Fintype A] : Good (Eq : Rel A) 1 := by
  refine ⟨fun _ _ e => e.symm,one_pos,?_,?_,?_⟩
  · intro i j k l e f
    subst j; subst l
    exact ⟨Equiv.swap i k,fun _ _ => Equiv.injective _ |>.eq_iff,by simp,by simp⟩
  · intro i; simp [row]
  · intro f h i; simpa [row] using h i

theorem cliqueRow (f : A → ℝ) (i : A) : row (clique A) f i = (∑ j, f j) - f i := by
  unfold row clique
  rw [eq_sub_iff_add_eq]
  conv_lhs => rhs; rw [← Fintype.sum_ite_eq i f]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i=j <;> simp [h]

theorem cliqueGood (A : Type) [Fintype A] (h : 2 ≤ Fintype.card A) :
    Good (clique A) (Fintype.card A - 1 : ℝ) := by
  have u : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast h
  refine ⟨fun _ _ e => Ne.symm e,by linarith,?_,?_,?_⟩
  · intro i j k l x y
    obtain ⟨p,pi,pj⟩ := Nut19.perm_two x y
    exact ⟨p,fun _ _ => not_congr p.injective.eq_iff,pi,pj⟩
  · intro i; simp [cliqueRow]
  · intro f e i
    have d (j : A) : f j = ∑ m, f m := by
      have g := e j; rw [cliqueRow] at g; exact (sub_eq_zero.mp g).symm
    have q : (∑ j, f j) = ∑ _j : A, ∑ m, f m := sum_congr rfl (fun j _ => d j)
    simp only [sum_const,card_univ,nsmul_eq_mul] at q
    rw [d i]
    exact (mul_eq_zero.mp (show ((Fintype.card A:ℝ)-1)*(∑ m, f m)=0 by linarith)).resolve_left
      (by linarith)

end NutInc
