import ArchRelayChain
import ArchRelayExits
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
/-- The position reached from the second row, before playing at height four. -/
structure Window (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  bound : ∀ x, P x → x≤3*a+k ∨ 4*a+1≤x ∧ x≤4*a+k
  full : ∀ x, 2*a+k+2≤x → x<3*a → P x
  q0 : P (3*a)
  q1 : P (3*a+1)
  below : pop P (2*a) (3*a)%2=0
  above : pop P (3*a) (4*a)%2=0

def span (a k : Nat) (P : Pos) := pop P (4*a+1) (4*a+k+1)

/-- No points between the Q row and the surviving part of the next row.
    The first two positions in that next row must also be absent. -/
structure Roof (a c k n : Nat) (P : Pos) : Prop extends Ready a c P where
  bound : ∀ x, P x → x≤3*a+k ∨ 4*a+2≤x ∧ x≤4*a+k
  full : ∀ x, 2*a+k+2≤x → x<3*a → P x
  q0 : P (3*a)
  q1 : P (3*a+1)
  below : pop P (2*a) (3*a)%2=0
  above : pop P (3*a) (4*a)%2=0
  roof : pop P (4*a+2) (4*a+k+1)%2=0

theorem Roof.window (h : Roof a c k n P) : Window a c k n P :=
  ⟨h.toReady,fun x p=>by have :=h.bound x p;omega,h.full,h.q0,h.q1,h.below,h.above⟩

def Foundation (a c k n : Nat) := ∀ P, Base a c k n P → Loss a c off P

theorem Window.d0 (s : Size a c k n) (h : Window a c k n P) : P (2*a) := by
  have :=s.sum
  exact h.toReady.down s (Nat.le_refl _) h.q0 (by unfold D;omega)

theorem Window.d1 (s : Size a c k n) (h : Window a c k n P) : P (2*a+1) := by
  have :=s.sum
  exact h.toReady.down s (by omega) h.q1 (by unfold D;omega)

theorem Window.d2 (s : Size a c k n) (h : Window a c k n P)
    (l : 4*a+2≤x) (p : P x) : P (2*a+2) :=
  h.toReady.down s (by omega) p (by unfold D;omega)

def bare (a : Nat) (P : Pos) : Pos := fun x => P x ∧ x<4*a

theorem ground (s : Size a c k n) (h : Window a c k n P) : Base a c k n (bare a P) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  refine ⟨⟨⟨fun x p=>h.ok.1 x p.1,?_⟩,fun x u v=>⟨h.gen _ u v,by omega⟩⟩,?_,
    ⟨h.d1 s,by omega⟩,iff_of_true ⟨h.full _ (by omega) (by omega),by omega⟩
      ⟨h.d0 s,by omega⟩,fun i l r=>⟨h.full _ (by omega) (by omega),by omega⟩,
      fun _=>⟨h.q1,by omega⟩,?_,?_⟩
  · intro y p x u l q
    exact ⟨h.ok.2 y p.1 x u l q, Nat.lt_of_le_of_lt l p.2⟩
  · intro y p;have :=h.bound _ p.1;have :=p.2;omega
  · rw [popEq (Q:=P) (by intro y _ v;exact and_iff_left (show y<4*a by omega)),h.below]
  rw [popEq (Q:=P) (by intro y _ v;exact and_iff_left v),h.above]

theorem flat (s : Size a c k n) (h : Window a c k n P) (f : Foundation a c k n)
    (p : P x) (l : x≤2*a+2 ∨ x=3*a)
    (e₁ : x=2*a+2 → ¬P (4*a+1)) : Play a c off true (cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  have u : cut a c P x=cut a c (bare a P) x := by
    funext y;apply propext;constructor
    · intro e;refine ⟨⟨e.1,?_⟩,e.2⟩
      have :=h.bound _ e.1
      have g : x=2*a+2 → y≠4*a+1 := fun hx hy=>e₁ hx (hy ▸ e.1)
      exact Nat.lt_of_not_ge (fun w=>e.2 (by unfold D;omega))
    exact fun e=>⟨e.1.1,e.2⟩
  rw [u]
  cases f _ (ground s h) with
  | all _ v => exact v x ⟨p,by omega⟩

theorem single (s : Size a c k n) (l : g≤x) (r : x<g+a) (p : P x) :
    pop (cut a c P x) g (g+a)+1=pop P g (g+a) := by
  have :=s.sum
  apply popDrop l r p
  intro y b e;unfold cut D;apply and_congr_right;intro;omega

theorem double (s : Size a c k n) (l : g≤x) (r : x<g+a) (p : P x)
    (w : g≤y) (u : y<g+a) (q : P y) (e : x≠y) (v : pop P g (g+a)%2=0) :
    pop (duo a c P x y) g (g+a)%2=0 := by
  have i:=s.sum
  have b:=single s l r p
  have z:=single s w u (P:=cut a c P x) ⟨q, by unfold D;omega⟩
  unfold duo;omega

theorem twoR (s : Size a c k n) (h : Window a c k n P) (l : 2*a≤x) (r : x<3*a)
    (p : P x) (w : 2*a≤y) (u : y<3*a) (q : P y) (e : x≠y) :
    pop (duo a c P x y) (2*a) (3*a)%2=0 := by
  have z:=h.below;rw [show 3*a=2*a+a by omega] at z ⊢
  exact double s l (by omega) p w (by omega) q e z
#print axioms ground
#print axioms twoR
end Relay
end
end Current.Wide.Arch



