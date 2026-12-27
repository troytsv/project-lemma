import ArchSpanCrownEnd
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Crown.special (s : Data a c k n) (h : Crown a c k P)
    (l : lo a k+a≤x) (r : x<hi a+a) (p : P x)
    (t : First a k (cut a c P x) i) (e : i%2≠0)
    (ih : Again a c (Crown a c k) P) : ¬goodAt a c off P x := by
  have :=s.ranges;have :=t.high;have :=t.low
  have xi:x<i+a:=by
    by_cases z:x=i+a
    · exact False.elim (t.on.2 (.inl z))
    apply Nat.lt_of_not_ge;intro u
    refine e (h.first i ⟨t.low,t.high,t.on.1,?_⟩)
    intro y l d q;exact t.left _ l d ⟨q,by unfold D;omega⟩
  rcases h.form with q|⟨j,j₁,j₂,j₃,f⟩
  · exact (h.toProng s l r p ⟨q,by unfold D;omega⟩ t e).reject
  have v:=f (x-a) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at v
  have :=v.mp p
  have xj:x=j+a:=by
    apply Classical.byContradiction;intro b
    exact t.left _ j₁ (by omega)
      ⟨(f j j₁ (by omega)).mpr (by omega),by unfold D;omega⟩
  have :=(f i t.low t.high).mp t.on.1
  have y:cut a c P x (j+1+a):=⟨(f _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  apply retaliate y
  apply ih _ _ p
  have b (i) (l:lo a k≤i) (u:i<hi a) :
      duo a c P x (j+1+a) (i+a) ↔ j+2≤i ∧ i<hi a-1:=by
    rw [duo_eq,f i l u];unfold Gone D;omega
  have a₁:lo a k≤j+2:=by omega
  have a₂:j+2<hi a-1:=by omega
  refine ⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,?_,?_,
    .inr ⟨_,a₁,a₂,by omega,b⟩⟩
  · intro i l d;rw [below2 (by omega) (by omega)];exact h.bottom _ l d
  · intro i l;rw [duo_eq,h.endLine _ l];unfold endY Gone D;omega
  · rw [bandCount a₁ (by omega) (by omega) b];omega
  intro i t
  have g:First a k (duo a c P x (j+1+a)) (j+2):=by
    refine ⟨a₁,by omega,(b _ a₁ (by omega)).mpr (by omega),?_⟩
    intro d l e p;have :=(b _ l (by omega)).mp p;omega
  rw [t.unique g];omega
#print axioms Crown.special
end Span
end
end Current.Wide.Arch

