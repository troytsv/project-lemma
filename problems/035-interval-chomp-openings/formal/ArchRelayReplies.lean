import ArchRelayRoof
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem replyD (s : Size a c k n) (h : Window a c k n P) (f : Foundation a c k n)
    (l : 2*a+2<x) (r : x≤2*a+k+1) (p : P x) (d : P (2*a+2))
    (clear : ¬P (4*a+1) ∨ 2*a+n+2≤x) :
    Play a c off true (cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  let Q:=duo a c P x (2*a+2)
  have q0 : Q (3*a) := ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have q1 : Q (3*a+1) := ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩
  have v : ∀ y, Q y → y<3*a+2 := by
    intro y t
    have g:=h.bound y t.1.1
    have e : y≠4*a+1 := by
      intro z;rcases clear with u|u
      · exact u (z ▸ t.1.1)
      exact t.1.2 (by unfold D;omega)
    exact Nat.lt_of_not_ge fun w=>t.2 (by unfold D;omega)
  refine .pick (x:=2*a+2) ⟨d,by unfold D;omega⟩ (f Q ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),fun y t=>by have :=v y t;omega,
    ⟨⟨h.d1 s,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,fun _=>q1,
    twoR s h (by omega) (by omega) p (by omega) (by omega) d (by omega),?_⟩
  · exact iff_of_true ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨h.d0 s,by unfold D;omega⟩,by unfold D;omega⟩
  · intro i b e
    exact ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rw [popFront Q (by omega : 3*a<4*a),popFront Q (by omega : 3*a+1<4*a),bit1 q0,bit1 q1,
    pop0 (by intro y b _ t;exact Nat.not_le.mpr (v _ t) b)]

theorem replyN (s : Size a c k n) (h : Window a c k n P) (f : Foundation a c k n)
    (e : x=2*a+k+n) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  let Q:=duo a c P x (2*a)
  have v : ∀ y, Q y → y<3*a := by
    intro y t
    have g:=h.bound y t.1.1
    exact Nat.lt_of_not_ge fun w=>t.2 (by unfold D;omega)
  refine .pick (x:=2*a) ⟨h.d0 s,by unfold D;omega⟩ (f Q ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),fun y t=>by have :=v y t;omega,
    ⟨⟨h.d1 s,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,
    fun t=>False.elim ((Nat.lt_irrefl _) (v _ t)),
    twoR s h (by omega) (by omega) p (by omega) (by omega) (h.d0 s) (by omega),?_⟩
  · exact iff_of_false (fun u=>u.1.2 (.inl e)) (fun u=>u.2 (.inl rfl))
  · intro i b g
    exact ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  rw [pop0 (by intro y b _ t;exact Nat.not_le.mpr (v _ t) b)]

theorem replyQ (s : Size a c k n) (h : Window a c k n P) (f : Foundation a c k n)
    (l : 3*a<x) (r : x≤3*a+k) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  let Q:=duo a c P x (3*a)
  have v : ∀ y, y<3*a → (Q y ↔ P y) := by
    intro y u
    exact ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine .pick (x:=3*a) ⟨h.q0,by unfold D;omega⟩ (f Q ?_)
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,(v _ (by omega)).mpr (h.d1 s),?_,
    fun i _ _=>(v _ (by omega)).mpr (h.full _ (by omega) (by omega)),
    fun t=>False.elim (t.2 (.inl rfl)),?_,?_⟩
  · intro y t
    have g:=h.bound y t.1.1
    exact Nat.le_of_not_gt fun w=>t.2 (by unfold D;omega)
  · exact iff_of_true ((v _ (by omega)).mpr (h.full _ (by omega) (by omega)))
      ((v _ (by omega)).mpr (h.d0 s))
  · rw [popEq (Q:=P) (fun y _ e=>v y e),h.below]
  have z:=h.above;rw [show 4*a=3*a+a by omega] at z ⊢
  exact double s (by omega) (by omega) p (by omega) (by omega) h.q0 (by omega) z
#print axioms replyD
#print axioms replyN
#print axioms replyQ
end Relay
end
end Current.Wide.Arch



