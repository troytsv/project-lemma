import ArchRelayLocal
import ArchRelaySillChain
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
def Support (a c k n : Nat) := ∀ P, Sill a c k n P → Loss a c off P

structure Long (a c k n t : Nat) (P : Pos) : Prop extends Window a c k n P where
  lo : 2≤t
  hi : t≤n+1
  fixed : ∀ y, 2*a+n+2≤y → y<3*a → P y
  strip : ∀ y, 3*a≤y → y<4*a → (P y ↔ y<3*a+t)
  even : span a k P%2=0

theorem Long.topAt (s : Size a c k n) (h : Long a c k n t P) (l : 4*a≤x) (p : P x) :
    4*a+1≤x ∧ x<4*a+t := by
  have :=s.sum;have :=s.offset;have :=s.big;have w:=h.bound _ p
  have v:=h.toReady.down s (by omega : 2*a≤x-a) p (by unfold D;omega)
  have :=(h.strip _ (by omega) (by omega)).mp v
  omega

theorem Long.mid (s : Size a c k n) (h : Long a c k n t P) :
    pop P (2*a+2) (2*a+n+2)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd;have :=s.wide
  have b:=h.below
  rw [popFront P (by omega : 2*a<3*a),popFront P (by omega : 2*a+1<3*a),
    bit1 (h.toWindow.d0 s),bit1 (h.toWindow.d1 s),
    Rim.popAdd P (by omega : 2*a+2≤2*a+n+2) (by omega : 2*a+n+2≤3*a),
    popfull h.fixed] at b
  omega

theorem Long.spare (s : Size a c k n) (h : Long a c k n t P)
    (l : 2*a+2≤x) (r : x<2*a+n+2) (p : P x)
    (d : min t (x-2*a)%2=0) :
    ∃ y, 2*a+min t (x-2*a)≤y ∧ y<2*a+n+2 ∧ P y ∧ x≠y := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide;have :=h.lo
  let v:=min t (x-2*a)
  have m:=h.mid s
  have a₁ : ∀ y,2*a+2≤y → y<2*a+v → P y := by
    intro y b e
    have w : y<2*a+t := by unfold v at e;omega
    have q:=(h.strip (y+a) (by omega) (by omega : y+a<4*a)).mpr (by omega)
    exact h.toReady.down s (by omega) q (by unfold D;omega)
  have f:=popDrop (Q:=cut a c P x) l r p (by
    intro z w e;unfold cut D;apply and_congr_right;intro;omega)
  change v%2=0 at d
  have g : 2*a+v≤x := by unfold v;omega
  have z : 2≤v := by unfold v;omega
  have b:=popfull (P:=cut a c P x) (l:=2*a+2) (r:=2*a+v)
    (by intro y u e;exact ⟨a₁ y u e,by unfold D;omega⟩)
  rw [Rim.popAdd (cut a c P x) (by omega : 2*a+2≤2*a+v)
    (by omega : 2*a+v≤2*a+n+2),b] at f
  obtain ⟨y,u,w,g⟩:=popPoint (P:=cut a c P x) (l:=2*a+v) (r:=2*a+n+2) (by omega)
  exact ⟨y,u,w,g.1,fun e=>g.2 (.inl e)⟩

theorem Long.aMove (s : Size a c k n) (o : n%2=1) (f : Foundation a c k n)
    (h : Long a c k n t P) (x₀ : P (4*a+1)) (l : 4*a≤x) (p : P x) :
    Play a c off true (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  have b:=h.bound _ p
  have e:=h.even;unfold span at e
  obtain ⟨y,u,w,q,z,d⟩ : ∃ y, 4*a+1≤y ∧ y<4*a+k+1 ∧ P y ∧ y≠x ∧
      (x=4*a+1 ∨ y=4*a+1) := by
    by_cases z : x=4*a+1
    · obtain ⟨y,i,j,q,d⟩:=popOther (by omega : 4*a+1≤x) (by omega : x<4*a+k+1) p e
      exact ⟨y,i,j,q,d,.inl z⟩
    exact ⟨4*a+1,by omega,by omega,x₀,Ne.symm z,.inr rfl⟩
  let Q:=duo a c P x y
  have v (i) (ui : i<4*a) : Q i ↔ P i :=
    ⟨fun t=>t.1.1,fun t=>⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have g : Window a c k n Q :=
    ⟨(h.toReady.keep s (by omega)).keep s (by omega),fun y u=>h.bound _ u.1.1,
      fun y d g=>(v _ (by omega)).mpr (h.full y d g),(v _ (by omega)).mpr h.q0,
      (v _ (by omega)).mpr h.q1,by rw [popEq (Q:=P) (fun i _ z=>v i (by omega)),h.below],
      by rw [popEq (Q:=P) (fun i _ z=>v i z),h.above]⟩
  refine .pick (x:=y) ⟨q,by unfold D;omega⟩ (liftRoof s o f (noOne s g ?_ ?_))
  · exact fun r=>d.elim (fun z=>r.1.2 (.inl z)) (fun z=>r.2 (.inl z))
  have a₁:=popDrop (Q:=cut a c P x) (by omega : 4*a+1≤x) (by omega : x<4*a+k+1) p (by
    intro i e f;unfold cut D;apply and_congr_right;intro;omega)
  have a₂:=popDrop (Q:=Q) u w (P:=cut a c P x) ⟨q,by unfold D;omega⟩
    (by intro i e f;unfold Q duo cut D;apply and_congr_right;intro;omega)
  change pop Q (4*a+1) (4*a+k+1)%2=0
  omega
#print axioms Long.spare
#print axioms Long.aMove
end Relay
end
end Current.Wide.Arch

