import NearLineMiddleHingeOddZero
import NearLineMiddleHingeOddLast
import NearLineMiddleHingeOddPen
namespace NearPass.Hinge
open Interval NearRim Hall Band OddFar
set_option maxHeartbeats 1500000

theorem Split.highB {a c r x : Nat} {P : Board}
    (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (pl : PlainLaw a c)
    (ml : ∀ i, P (a+i) → c-2≤i → i<k a c → T a (cut a c P (a+i)) a%2≠1 →
      ¬goodAt a c off P (a+i))
    (u : Split a c r P) (p : P x) (lo : a+(c-2)≤x) (hi : x<2*a) :
    ¬goodAt a c off P x := by
  have :=s.width;have :=s.offset;have ke : k a c=a+1-c := rfl
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤x by omega)
  intro w
  apply (recursion.mp w.2).2
  by_cases e : T a (cut a c P (a+i)) a%2=1
  · exact ⟨_,zeroAfter s (twoRowsLaw s ll hl) u p (by omega) (by omega) e⟩
  by_cases v : i<k a c
  · exact (ml i p (by omega) v e w).elim
  have f : F a c (cut a c P (a+i))%2=1 := by
    have :=farCut s u (i:=i) (by omega) (by omega)
    rw [counts s] at e;omega
  have l : k a c<i := by
    by_cases g : k a c<i
    · exact g
    unfold F at f
    rw [pop0 (by intro y l r q;have :=q.2;unfold D at this;omega)] at f
    omega
  by_cases j : i<a-2
  · exact ⟨_,toPlain s pl u l j p⟩
  change ∃ y, goodAt a c off (cut a c P (a+i)) y
  rcases (show a+i=2*a-2 ∨ a+i=2*a-1 by omega) with d|d
  · rw [d] at f ⊢;exact ⟨_,penalty s ll u f⟩
  rw [d] at f ⊢;exact ⟨_,toOrigin s (originLaw s ll hl) u f⟩

#print axioms Split.highB
end NearPass.Hinge

