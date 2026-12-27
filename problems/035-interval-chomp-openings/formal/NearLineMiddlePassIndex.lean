import NearLineMiddlePassSpine
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def Stamp (a c : Nat) (P : Board) (n : Nat) :=
  (P (3*a-3) ↔ n%2=1) ∧ (P (3*a-2) ↔ n/2%2=1) ∧ (P (3*a-1) ↔ n/4%2=1) ∧
  (P (3*a) ↔ n/8%2=1) ∧ (P (3*a+(c-2)) ↔ n/16%2=1)

structure Gate (a c : Nat) (P : Board) extends Frame a c P where
  row : ∀ z, a≤z → z<3*a-3 → P z
  next : ∀ z, 3*a<z → z<4*a-3 → z≠3*a+(c-2) → P z

structure Scar (a c i : Nat) (P : Board) extends Core a c i P where
  lowD : ∀ z, 3*a<z → z<3*a+(c-2) → P z
  roof : ∀ z, P z → z<4*a+i
  start : ∀ z, P z → 4*a≤z → 4*a+(i-(c-1))≤z

def E (a : Nat) (P : Board) := pop P (4*a) (5*a)

def Wide (a c i : Nat) := k a c-1≤i ∧ i≤a-4 ∧ i%2=1

theorem Gate.wide (s : Size a c) (g : Gate a c P) (r : Wide a c i) :
    Scar a c i (cut a c P (2*a+i)) ∧ (i=a-4 → cut a c P (2*a+i) (4*a-5)) := by
  have := s.width;have := s.offset
  obtain ⟨j,h,o⟩ := r
  have ke : k a c=a+1-c := rfl
  refine ⟨⟨⟨g.toFrame.keep (by omega), j,h,o,
    fun _ l u=>survives (g.row _ l (by omega)) (by omega) (by omega),?_,
    fun _ l u _=>survives (g.next _ (by omega) (by omega) (by omega)) (by omega) (by omega)⟩,
    fun _ l u=>survives (g.next _ l (by omega) (by omega)) (by omega) (by omega),?_,?_⟩,?_⟩
  · intro z l u
    rw [cut,and_iff_right (g.row _ (by omega) u)]
    unfold D;omega
  · intro z p;have := p.2;unfold D at this;omega
  · intro z p b;have := p.2;unfold D at this;omega
  intro y;exact survives (g.next _ (by omega) (by omega) (by omega)) (by omega) (by omega)

theorem Gate.total (s : Size a c) (r : Wide a c i) :
    E a (cut a c P (2*a+i))=pop P (4*a+(i-(c-1))) (4*a+i) := by
  have := s.width;have := s.offset;have := r.2.1
  unfold E
  rw [Gap.add _ (j:=4*a+i) (by omega) (by omega),
    Gap.add _ (j:=4*a+(i-(c-1))) (by omega) (by omega),
    pop0 (l:=4*a) (by intro z l t p;have := p.2;unfold D at this;omega),
    pop0 (l:=4*a+i) (by intro z l t p;have := p.2;unfold D at this;omega),
    Nat.zero_add,Nat.add_zero]
  exact popEq (fun _ _ _=>⟨And.left,fun h=>⟨h,by unfold D;omega⟩⟩)

theorem Stamp.preserves (d : Stamp a c P n)
    (g : ∀ z, 3*a-3≤z → z≤3*a+(c-2) → (z≤3*a ∨ z=3*a+(c-2)) → (Q z ↔ P z)) :
    Stamp a c Q n :=
  ⟨(g _ (by omega) (by omega) (by omega)).trans d.1,
   (g _ (by omega) (by omega) (by omega)).trans d.2.1,
   (g _ (by omega) (by omega) (by omega)).trans d.2.2.1,
   (g _ (by omega) (by omega) (by omega)).trans d.2.2.2.1,
   (g _ (by omega) (by omega) (by omega)).trans d.2.2.2.2⟩

theorem Stamp.wide (s : Size a c) (d : Stamp a c P n) (r : Wide a c i) :
    Stamp a c (cut a c P (2*a+i)) n := by
  have := s.width;have := s.offset
  obtain ⟨j,h,o⟩ := r;unfold k at j
  exact d.preserves (fun _ _ _ _=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩)

def Live (a c i : Nat) (P : Board) := Scar a c i P ∧ (i=a-4 → P (4*a-5))

#print axioms Gate.wide

end
end NearPass.Index
