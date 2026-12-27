module

public import Lemma034.FourStrips

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f : Nat → Nat}
variable {Q : Quad} {Bv : Nat → Quad} {F : Nat → Nat → Nat}

namespace Regular
variable (v : Regular R U d h Q f) (s : Clean R d h Q f x l)
include v s

theorem gap (e : x≤h) :
    num d (col R x l Q.a)=num d (col R x l Q.b)+1 ∧
    num d (col R x l (Q.a+Q.w))=num d (col R x l (Q.b+Q.w)) := by
  obtain ⟨_,b,_⟩ := v.size
  have c := v.size.1
  have p := v.sameNum s (i:=0) (.inl rfl)
  have q := v.sameNum s (i:=Q.w) (.inr rfl)
  have off : ¬current R x l (Q.a+Q.k) :=
    fun t => t.2.1 ((s x (by simp)).diagonal e)
  have inc : ∀ i, corner Q i → i ≠ Q.a →
      num d (extra R d Q.k x l i)=num d (col R x l i)+1 :=
    fun _ a r => gain v.hole.2 v.hole.1 (v.untouched s a r)
  rw [Nat.add_zero,Nat.add_zero,noGain off,inc Q.b (.inr (.inr (.inl rfl))) (by omega)] at p
  rw [inc (Q.a+Q.w) (.inr (.inl rfl)) (by omega),
      inc (Q.b+Q.w) (.inr (.inr (.inr rfl))) (by omega)] at q
  exact ⟨p,Nat.add_right_cancel q⟩

theorem exactOne (full : ∀ i, d≤i → R i) (e : x≤h) :
    num (d+h) (meet R x l Q.a)+num (d+h) (meet R x l (Q.b+Q.w)) =
    num (d+h) (meet R x l Q.b)+num (d+h) (meet R x l (Q.a+Q.w))+1 := by
  obtain ⟨_,u,t⟩ := v.size
  obtain ⟨left,right⟩ := v.gap s e
  have a := sameStrip full s
  have b := shortStrip (x:=x) (l:=l) (d:=d) (R:=R) t
  have c := shortStrip (x:=x) (l:=l) (d:=d) (R:=R) (h:=h) (p:=Q.a) (w:=Q.w) (by omega)
  rw [← decompose full (by omega : Q.a≤h),← decompose full t,
      ← decompose full (by omega : Q.b≤h),← decompose full (by omega : Q.a+Q.w≤h)]
  omega

end Regular
end Chomp.Marks4
