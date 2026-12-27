import ArchGateInner
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
/-- The last column stands apart. Index the upper strip by the lower coordinate. -/
def lo (a k : Nat) := 4*a+k+1
def hi (a : Nat) := 5*a-1
def v (a k : Nat) (P : Pos) := pop P (lo a k) (hi a)
def w (a k : Nat) (P : Pos) := pop P (lo a k+a) (hi a+a)
def even (a k : Nat) (P : Pos) := v a k P%2=0 ∧ w a k P%2=0

structure First (a k : Nat) (P : Pos) (i : Nat) : Prop where
  low : lo a k≤i
  high : i<hi a
  on : P (i+a)
  left : ∀ j, lo a k≤j → j<i → ¬P (j+a)

def key (a k : Nat) (P : Pos) :=
  ¬P (hi a+a) ∧ ((¬P (hi a) ∧ v a k P%2=1 ∧ w a k P%2=0) ∨
   (P (hi a) ∧ w a k P%2=1 ∧ ∃ i, First a k P i ∧ v a k P%2≠i%2))

def moveTo (a c k : Nat) (P : Pos) (J : Pos → Prop) :=
  ∃ x, lo a k≤x ∧ P x ∧ J (cut a c P x)

theorem First.unique (h : First a k P i) (g : First a k P j) : i=j := by
  by_cases d:i<j
  · exact False.elim (g.left _ h.low d h.on)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun u=>h.left _ g.low u g.on) (by omega)

theorem pickW (y : w a k P%2=1) : ∃ i, First a k P i := by
  unfold w at y
  obtain ⟨t,l,r,q,m⟩:=popMin (P:=P) (l:=lo a k+a) (r:=hi a+a) (by omega)
  exact ⟨t-a,by omega,by omega,by rw [Nat.sub_add_cancel (by omega)];exact q,
    fun j d e=>m _ (by omega) (by omega)⟩

theorem prior (s : Size a c k n) (h : Ready a c P) (y : P (j+a))
    (l : lo a k≤i) (t : i≤j) (u : j≤hi a) : P i := by
  have :=s.sum;have :=s.offset;have :=s.wide
  unfold lo at l;unfold hi at u
  exact h.down s (by omega) y (by unfold D;omega)

theorem fill (s : Size a c k n) (o : n%2=1) (h : Ready a c P) (y : P (hi a+a)) :
    P (hi a) ∧ v a k P%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  refine ⟨prior s h y (by unfold lo hi;omega) (Nat.le_refl _) (Nat.le_refl _),?_⟩
  unfold v
  rw [popfull (fun i l r=>prior s h y l (by omega) (Nat.le_refl _))]
  unfold lo hi;omega

theorem highCases (s : Size a c k n) (h : Rail a c k n d L P)
    (t : lo a k≤x) (u : P x) :
    (lo a k≤x ∧ x≤hi a) ∨ (∃ i, lo a k≤i ∧ i≤hi a ∧ x=i+a) := by
  have :=h.region s u
  unfold lo at *;unfold hi
  by_cases b:x<5*a
  · exact .inl ⟨t,by omega⟩
  exact .inr ⟨x-a,by omega,by omega,by omega⟩

theorem Face.top (s : Size a c k n) (h : Face a c k n d L p g r P)
    (e : lo a k≤x) : Face a c k n d L p g r (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.wide
  unfold lo at e
  refine ⟨⟨⟨h.toReady.keep s (by omega),fun j l t=>⟨h.haveAt j l t,by unfold D;omega⟩⟩,
    h.width,?_,?_⟩,h.cases,?_⟩
  · intro i l u;unfold cut;rw [and_iff_left (by unfold D;omega),h.line _ l u]
  · intro i l u;unfold cut;rw [and_iff_left (by unfold D;omega),h.layer _ l u]
  intro i l u;unfold cut;rw [and_iff_left (by unfold D;omega),h.mask _ l u]
#print axioms Face.top
#print axioms fill
end Gate
end
end Current.Wide.Arch

