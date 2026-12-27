import ArchSpanShelfX
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

def wiped (a c k x y : Nat) (P : Pos) :=
  ∀ z,lo a k+2*a≤z → P z → Gone a c x y z

theorem Shelf.cleared (s : Data a c k n) (h : Shelf a c k i P)
    (u : wiped a c k x y P) : ∀ z, duo a c P x y z → z<endY a k := by
  have :=s.ranges
  intro z p
  have z₁:z≠endY a k:=fun e=>h.noY (e ▸ p.1.1)
  have z₂:z<lo a k+2*a:=Nat.lt_of_not_ge fun v=>((duo_eq ..).mp p).2 (u _ v p.1.1)
  unfold endY at *;omega

theorem Shelf.align (s : Data a c k n) (h : Shelf a c k i P)
    (l : lo a k+a<x) (r : lo a k+a<y) : aligned a k (duo a c P x y) := by
  have :=s.ranges
  intro j t
  have g:First a k (duo a c P x y) (lo a k):=
    ⟨Nat.le_refl _,by omega,(below2 l r).mpr (h.fullW _ (Nat.le_refl _) (by omega)),fun _ l d=>by omega⟩
  rw [t.unique g];omega

theorem Shelf.yy (s : Data a c k n) (h : Shelf a c k i P)
    (l : lo a k+a≤x) (d : x<endY a k) (p : P x)
    (r : lo a k+a≤y) (g : y<endY a k) (q : P y) (ne : x≠y)
    (w₀ : wiped a c k x y P)
    (mode : (Inner a k P ∧ ((x<hi a+a ∧ y<hi a+a) ∨ (lo a k+a<x ∧ lo a k+a<y))) ∨
      ((x<hi a+a ↔ y<hi a+a) ∧ lo a k+a<x ∧ lo a k+a<y)) :
    Answer a c P x y := by
  have :=s.ranges;have :=h.inU
  have q₀:cut a c P x y:=⟨q,by unfold endY at d g;unfold D;omega⟩
  refine ⟨p,q₀,?_⟩
  have bd:=h.cleared s w₀
  have t₀:=h.stats s
  have t₁:=h.balance
  have e:=yCount s l d p
  have f:=yCount s r g q₀
  rw [show cut a c (cut a c P x) y=duo a c P x y from rfl] at f
  have w:w a k (duo a c P x y)%2=high a k (duo a c P x y)%2 ∧
      ((x<hi a+a ↔ y<hi a+a) → w a k (duo a c P x y)%2=0) := by
    by_cases b:x<hi a+a
    · have :=e.1 b
      by_cases v:y<hi a+a
      · have :=f.1 v;omega
      have :=f.2 (by omega);omega
    have :=e.2 (by omega)
    by_cases v:y<hi a+a
    · have :=f.1 v;omega
    have :=f.2 (by omega);omega
  have st:Inner a k P → short a k (duo a c P x y):=by
    intro inn z p
    have t:=bd z p;unfold endY at t
    exact inn.1 z (by omega) p.1.1
  have hx : helper a (duo a c P x y):=by
    have on (z) (b:hi a<z) (w:z≤hi a+2) (e:z≠i):duo a c P x y z:=
      (below2 (by omega) (by omega)).mpr ((h.lower _ (by omega) (by omega)).mpr e)
    by_cases z:hi a+1=i
    · exact ⟨_,by omega,Nat.le_refl _,on _ (by omega) (Nat.le_refl _) (by omega)⟩
    exact ⟨_,by omega,by omega,on _ (by omega) (by omega) z⟩
  apply Opened.loss s
  refine ⟨⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,bd,?_,?_⟩,w.1,?_⟩
  · intro j u e;exact (below2 (by omega) (by omega)).mpr ((h.lower _ u (by omega)).mpr (by omega))
  · unfold mid;rw [keep2 l r];change mid a k P%2=1;omega
  · rcases mode with b|b
    · exact .inl (st b.1)
    exact .inr ⟨hx,h.align s b.2.1 b.2.2⟩
  · intro j
    rcases mode with ⟨_,b|b⟩|b
    · have :=w.2 (iff_of_true b.1 b.2);omega
    · exact h.align s b.1 b.2
    exact h.align s b.2.1 b.2.2
  intro j
  rcases mode with b|b
  · exact st b.1
  have :=w.2 b.1;omega
#print axioms Shelf.yy
end Span
end
end Current.Wide.Arch

