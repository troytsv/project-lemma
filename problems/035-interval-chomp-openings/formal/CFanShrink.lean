import CTwinsLoss
import CFanWin
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def upper (a p : Nat) := a+4-2*(p+4)
def top (p : Nat) := 2*p+3
def long (a p u v : Nat) := duo a (p+4) (EvenCut.freeGame a (p+4)) v u
def short (a p u v : Nat) := duo a (p+4) (ground a p) v u
def foldL (a p v : Nat) := if top p≤v ∧ v<upper a p then top p else v

theorem shortLegal (lo : 4≤p) (w : 4*p+14≤a) (t : u≤p) :
    Legal a p (short a p u v) := by
  refine ⟨lo,w,fun _ e=>e.1.1,?_,?_⟩
  · intro x y g z d
    refine ⟨⟨g,fun q=>z.1.2 ?_⟩,fun q=>z.2 ?_⟩ <;> unfold D at * <;> omega
  intro i b h
  have m := h.2
  unfold D at m
  exact ⟨u,by omega,fun e=>e.2 (.inl rfl)⟩

theorem limitLong (w : 4*p+14≤a) (t : u≤p) (b : long a p u v x) :
    x<upper a p ∨ (a-3≤x ∧ x<a+p) ∨ (2*a-(p+3)≤x ∧ x<2*a+p) := by
  have := b.1.1
  have q := b.2
  unfold EvenCut.freeGame hole at this
  unfold D at q
  unfold upper; omega

theorem sameShort (lo : 4≤p) (w : 4*p+14≤a) (t : u≤p)
    (e : ¬zone (top p) (upper a p) z) :
    long a p u v z ↔ short a p u (foldL a p v) z := by
  unfold zone top upper at e
  unfold long short EvenCut.freeGame hole duo cut D ground foldL top upper
  split <;> omega

theorem twinSize (lo : 4≤p) (w : 4*p+14≤a) (t : u≤p) (even : a%2=0) :
    pop (long a p u v) (top p) (upper a p)%2 =
    pop (short a p u (foldL a p v)) (top p) (upper a p)%2 := by
  by_cases e : zone (top p) (upper a p) v
  · have r : pop (long a p u v) (top p) (upper a p)+1=upper a p-top p := by
      rw [popDrop (P:=fun _=>True) e.1 e.2 trivial, popfull (by simp)]
      intro z i j
      unfold long duo cut EvenCut.freeGame hole D
      unfold top at i; unfold upper at j
      simp only [true_and]
      omega
    have s : pop (short a p u (foldL a p v)) (top p) (upper a p)=0 := by
      apply pop0
      intro z i j f
      have m := f.1.1
      have q := f.1.2
      unfold zone at e; rw [foldL,ite_eq_left e] at q
      unfold ground at m
      unfold D top at q
      unfold top at i; unfold upper at j
      omega
    unfold top upper at *; omega
  have l : pop (long a p u v) (top p) (upper a p) = upper a p-top p := by
    apply popfull
    intro z i j
    unfold long duo cut EvenCut.freeGame hole D
    unfold zone top upper at e
    unfold top at i; unfold upper at j; omega
  have r : pop (short a p u (foldL a p v)) (top p) (upper a p)=1 := by
    refine popSingle (x:=top p) (Nat.le_refl _) (by unfold top upper; omega) ?_ ?_
    · unfold zone at e; rw [foldL,ite_eq_right e]
      unfold short duo cut ground D top
      unfold top upper at e
      omega
    intro z i j f
    have m := f.1.1
    unfold ground at m
    unfold top upper at *
    omega
  unfold top upper at *; omega

end
end Current.Fan
