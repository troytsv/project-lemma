import FanPassOne
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem single (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (b : ∀ z, P z → z<a ∨ z=a+1) (z : P 0) (o : P 1) (d : ¬P 2)
    (w : P (a+1)) (n : ground a c P%2=1) : Lose a c P := by
  have := s.width;have := s.offset
  have na : ¬P a := fun h => by have := b _ h;omega
  refine Play.all (fun h => h.2.elim (fun f => f z) (fun f => f.2.2 w)) ?_
  intro x q
  have h := g.1 _ q;unfold second hole at h
  have := b x q
  by_cases tt : x=a-1
  · subst x
    have r : small a 2 P := fun _ p => .inl (by have := b _ p;omega)
    exact noT s g (by omega) (fun _ p => (r _ p).imp_right Or.inr) (by omega)
      (by rw [vanish s r];simp)
  have pt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases e : x=0
  · subst x;exact Play.exit ⟨pt,.inl (gone _ _ _ _)⟩
  by_cases eb : x=a+1
  · subst x
    exact Play.exit ⟨pt,.inr ⟨iff_of_true (survives o (by omega) (by omega))
      (fun f => d f.1),fun f => na f.1,gone _ _ _ _⟩⟩
  have rem (y) (p : P y) (l : ¬D a c 1 y) : y<a := by
    have := b _ p;unfold D at l;omega
  by_cases e1 : x=1
  · subst x
    exact byT s (step g _) pt (i:=0) (by omega) (fun _ p => .inl (rem _ p.1 p.2))
      (by have := grDrop (a:=a) (c:=c) q (by omega);omega)
      (by unfold low;rw [pop0 (by intros;omega)])
  have y := survives (a:=a) (c:=c) (x:=x) o (by omega) (by omega)
  exact Play.pick y (emptyOdd s (pair g _ _) (survives pt (by omega) (by omega))
    (fun _ f => rem _ f.1.1 f.2)
    (survives (survives z (by omega) (by omega)) (by omega) (by omega))
    (iff_of_false (gone _ _ _ _) (fun f => d f.1.1))
    (by have := grTwo q (by omega) y (by omega);unfold duo at this;omega))

def shape (a c i : Nat) (P : Board) := P (a-1) ∧ P 0 ∧
  ((i=0 ∧ (P 1 ↔ P 2) ∧ ground a c P%2=1) ∨
   (i=1 ∧ P a ∧ ground a c P%2=0) ∨
   (i=2 ∧ P 1 ∧ ¬P 2 ∧ P (a+1) ∧ ground a c P%2=1))
def rim (a c i : Nat) (y : Nat) :=
  y<a ∨ (i=1 ∧ y=a) ∨ (i=2 ∧ y=a+1) ∨ (2*a+1-c+i≤y ∧ y<2*a-1)
theorem coreLoss (s : Size a c) (g : Legal a c P) (h : shape a c i P)
    (r : ∀ y, P y → rim a c i y) (hi : ∀ y, P y → y<2*a+1-c+i) :
    Lose a c P := by
  obtain ⟨t,z,h|h|h⟩ := h
  · exact emptyOdd s g t (fun _ p => by have := hi _ p;have := r _ p;unfold rim at this;have := h.1;omega) z h.2.1 h.2.2
  · exact singleton s g t h.2.1 (fun _ p => by have := hi _ p;have := r _ p;unfold rim at this;have := h.1;omega) h.2.2
  exact single s g t (fun _ p => by have := hi _ p;have := r _ p;unfold rim at this;have := h.1;omega)
    z h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem shape.keep (s : Size a c) (h : shape a c i P)
    (l : x<a-c ∧ y<a-c ∧ (i=1 ∨ 2<x ∧ 2<y) ∧ 0<x ∧ 0<y ∨ a+1<x ∧ a+1<y)
    (p : P x) (q : cut a c P x y) : shape a c i (duo a c P x y) := by
  have := s.width;have := s.offset
  have same : ground a c (duo a c P x y)%2=ground a c P%2 := by
    rcases l with l|l
    · have := grTwo p l.1 q l.2.1;omega
    unfold duo;rw [grSame (by omega),grSame (by omega)]
  have keep {v} (m : P v) (k : v<x+a) (j : v<y+a) (u : v≠x) (w : v≠y) :
      duo a c P x y v := survives (survives m u k) w j
  obtain ⟨t,z,h⟩ := h
  refine ⟨keep t (by omega) (by omega) (by omega) (by omega),
    keep z (by omega) (by omega) (by omega) (by omega),?_⟩
  rcases h with ⟨rfl,e,n⟩|⟨rfl,b,n⟩|⟨rfl,o,d,b,n⟩
  · left
    exact ⟨rfl,⟨fun f => keep (e.mp f.1.1) (by omega) (by omega) (by omega) (by omega),
      fun f => keep (e.mpr f.1.1) (by omega) (by omega) (by omega) (by omega)⟩,by omega⟩
  · exact .inr (.inl ⟨rfl,keep b (by omega) (by omega) (by omega) (by omega),by omega⟩)
  exact .inr (.inr ⟨rfl,keep o (by omega) (by omega) (by omega) (by omega),
    fun f => d f.1.1,keep b (by omega) (by omega) (by omega) (by omega),by omega⟩)
#print axioms single
end
end Rim.Fans
