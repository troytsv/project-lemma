module

public import Lemma029.Pieces

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Link

variable {A B : Type} [Field A] [Field B] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

variable {u v : ℕ} {X : Finset A} {Y : Finset B} {p d : ℕ}

def mark (A B : Type) [Field A] [Field B] (p u v i : ℕ) : A × B :=
  (((p:A)^i)^u,((p:B)^i)^v)

def Separated (A B : Type) [Field A] [Field B] (p u v d : ℕ) : Prop :=
  ∀ i j : Fin d, mark A B p u v i = mark A B p u v j ∨
    mark A B p u v i = -mark A B p u v j → i = j

def readPair (u v : ℕ) (z : A × B) : A × B := (z.1^u,z.2^v)

omit [Fintype A] [Fintype B] in
theorem signature (a : Part X u) (b : Part Y v) (o : Odd u) (t : Odd v)
    (p i : ℕ) (z : A × B) (h : z ∈ join X Y) :
    readPair u v (Shift.spread p (i,z)) = mark A B p u v i ∨
    readPair u v (Shift.spread p (i,z)) = -mark A B p u v i := by
  have eq (w : A × B) (e : w ∈ X ×ˢ Y) :
      readPair u v (Shift.spread p (i,w)) = mark A B p u v i := by
    obtain ⟨l,r⟩ := mem_product.mp e
    simp [readPair,Shift.spread,mark,nsmul_eq_mul,mul_pow,a.exp _ l,b.exp _ r]
  rcases joined.mp h with e|e
  · exact .inl (eq _ e)
  · right
    rw [← eq _ e]
    simp [readPair,Shift.spread,o.neg_pow,t.neg_pow]

omit [Fintype A] [Fintype B] in
theorem injection (a : Part X u) (b : Part Y v) (o : Odd u) (t : Odd v)
    (pa : (p:A) ≠ 0) (pb : (p:B) ≠ 0) (test : Separated A B p u v d) :
    Set.InjOn (Shift.spread (X:=A × B) p) (↑(range d ×ˢ join X Y) : Set (ℕ × A × B)) := by
  rintro ⟨i,x⟩ im ⟨j,y⟩ jm eq
  obtain ⟨hi,hx⟩ := mem_product.mp im
  obtain ⟨hj,hy⟩ := mem_product.mp jm
  have e : i=j := by
    apply congrArg Fin.val (test ⟨i,mem_range.mp hi⟩ ⟨j,mem_range.mp hj⟩ ?_)
    have l := signature a b o t p i x hx
    have r := signature a b o t p j y hy
    rw [eq] at l
    rcases l with l|l <;> rcases r with r|r
    · exact .inl (l.symm.trans r)
    · exact .inr (l.symm.trans r)
    · exact .inr (neg_eq_iff_eq_neg.mp (l.symm.trans r))
    · exact .inl (neg_injective (l.symm.trans r))
  subst j
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  simp only [Shift.spread,nsmul_eq_mul,Nat.cast_pow] at left right
  exact Prod.ext rfl (Prod.ext (mul_left_cancel₀ (pow_ne_zero i pa) left)
    (mul_left_cancel₀ (pow_ne_zero i pb) right))

theorem stays (a : Part X u) (b : Part Y v) (pa : (p:A) ≠ 0) (pb : (p:B) ≠ 0)
    (d : ℕ) (z : ℕ × A × B) (m : z ∈ range d ×ˢ join X Y) :
    Shift.spread p z ∈ Shift.both A B := by
  have h := joinUnit a b _ (mem_product.mp m).2
  simp only [Shift.both,mem_product,mem_erase,mem_univ,and_true] at h ⊢
  simp only [Shift.spread,nsmul_eq_mul,Nat.cast_pow]
  exact ⟨mul_ne_zero (pow_ne_zero _ pa) h.1,mul_ne_zero (pow_ne_zero _ pb) h.2⟩

theorem paired_real (A B : Type) [Field A] [Field B] [Fintype A] [Fintype B]
    (u v p d : ℕ) [Fact p.Prime] (o : Odd u) (t : Odd v)
    (ha : u ∣ Fintype.card A - 1) (hb : v ∣ Fintype.card B - 1)
    (ne : (-1:A) ≠ 1) (pa : (p:A) ≠ 0) (pb : (p:B) ≠ 0)
    (a' : (Fintype.card A : ZMod p) ≠ 1) (b' : (Fintype.card B : ZMod p) ≠ 1)
    (size : d*(2*u*v) = (Fintype.card A-1)*(Fintype.card B-1))
    (test : Separated A B p u v d) :
    realizes (Fintype.card A * Fintype.card B) (↑(2*u*v):ℝ) := by
  obtain ⟨X,a⟩ := parts A u ha
  obtain ⟨Y,b⟩ := parts B v hb
  have c := joinCard a b o ne
  refine ⟨A × B,inferInstance,inferInstance,Fintype.card_prod A B,allowed (join X Y),?_⟩
  rw [← c]
  have up : 0 < u := o.pos
  have vp : 0 < v := t.pos
  refine linkedGood _ (by rw [c]; positivity) (joinUnit a b) joinNeg (joinMul a b) ?_
  apply Shift.spreadInj _ p d a' b'
  exact Shift.cover _ p d (by rw [c]; exact size) (stays a b pa pb d) (injection a b o t pa pb test)

end Link

end NutInc
