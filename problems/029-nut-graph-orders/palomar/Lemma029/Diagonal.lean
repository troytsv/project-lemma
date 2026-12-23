module

public import Lemma029.Family

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Diag

variable {n : ℕ} [NeZero n] {D E : Rel (ZMod n)} {d e : ℝ}
variable {A B : Type} [Fintype A] [Fintype B]
variable {R : Rel A} {S : Rel B} {r s : ℝ}

/-- A sufficient special case of Rozman and Šparl's diagonal construction. -/
structure Base (D E : Rel (ZMod n)) (d e : ℝ) : Prop where
  first : Good D d
  second : Good E e
  type : E = D ∨ E = Eq
  simple : ∀ i, ¬D i i
  step : ∀ i, D i (i+1)

theorem bounded {I : Type} [Fintype I] {U : Rel I} {t : ℝ} (H : Good U t)
    {f : I → ℝ} {m : ℝ} (b : ∀ j, f j ≤ m) (i : I) : row U f i ≤ t*m := by
  rw [← constRow H.reg m i]
  apply sum_le_sum
  intro j _
  split <;> simp [b]

theorem tight {I : Type} [Fintype I] {U : Rel I} {t : ℝ} (H : Good U t)
    {f : I → ℝ} {m : ℝ} (b : ∀ j, f j ≤ m)
    {i : I} (a : row U f i = t*m) {j : I} (edge : U i j) : f j = m := by
  by_contra ne
  have h : row U f i < row U (fun _ => m) i := by
    apply sum_lt_sum
    · intro k _
      split <;> simp [b]
    · exact ⟨j,mem_univ _,by simp [edge,lt_of_le_of_ne (b _) ne]⟩
  rw [a,constRow H.reg] at h
  exact lt_irrefl _ h

theorem uniform (o : Odd n) (C : Base D E d e)
    (x : ZMod n → ℝ) (h : ∀ i, row E (row D x) i = e*(d*x i)) :
    ∀ i j, x i = x j := by
  obtain ⟨a,_,m⟩ := univ.exists_max_image x univ_nonempty
  have hi (i : ZMod n) : x i ≤ x a := m i (mem_univ i)
  have go (i j k : ZMod n) (u : E i j) (v : D j k) (top : x i = x a) : x k = x a := by
    have eq := tight C.second (bounded C.first hi) ((h i).trans (by rw [top])) u
    exact tight C.first hi eq v
  have step (i : ZMod n) (top : x i = x a) : x (i+2) = x a := by
    rw [show i+2=i+1+1 by ring]
    rcases C.type with same|diag
    · exact go i (i+1) _ (by rw [same]; exact C.step i) (C.step _) top
    · exact go (i+1) (i+1) _ (by rw [diag]) (C.step _)
        (go i i _ (by rw [diag]) (C.step i) top)
  have walk (k : ℕ) : x (a + (k:ZMod n)*2) = x a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; exact step _ ih
  obtain ⟨l,hl⟩ := o
  have inverse : ((l+1:ℕ):ZMod n)*2 = 1 := by
    have hz : ((2*l+1:ℕ):ZMod n) = 0 := by rw [← hl,ZMod.natCast_self]
    push_cast at hz ⊢; linear_combination hz
  have all (i : ZMod n) : x i = x a := by
    have w := walk ((i-a)*((l+1:ℕ):ZMod n)).val
    rwa [ZMod.natCast_zmod_val,mul_assoc,inverse,mul_one,add_sub_cancel] at w
  exact fun i j => (all i).trans (all j).symm

abbrev W (n : ℕ) (A B : Type) := (ZMod n × A) ⊕ (ZMod n × B)

def adj (D E : Rel (ZMod n)) (R : Rel A) (S : Rel B) : Rel (W n A B)
  | .inl x,.inl y => times D R x y
  | .inr x,.inr y => times E S x y
  | .inl (i,_),.inr (j,_) | .inr (j,_),.inl (i,_) => i=j

def clear (E : Rel (ZMod n)) (S : Rel B) := ∀ i b, E i i → ¬ S b b

def graph (C : Base D E d e) (F : Good R r) (H : Good S s) (t : clear E S) :
    SimpleGraph (W n A B) where
  Adj := adj D E R S
  symm := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) (⟨j,c⟩|⟨j,g⟩) h
    · exact ⟨C.first.sym h.1,F.sym h.2⟩
    · exact h
    · exact h
    · exact ⟨C.second.sym h.1,H.sym h.2⟩
  loopless := by
    constructor
    rintro (⟨i,a⟩|⟨i,b⟩) h
    · exact C.simple i h.1
    · exact t i b h.1 h.2

end Diag

end NutInc
