import DuoPassYOddBase
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def Close (x y : Nat) := (x%2=1 ∧ x+1=y) ∨ (y%2=1 ∧ y+1=x)
def Apart (k m x : Nat) := (3≤x ∧ x≤m) ∨ (k+4≤x ∧ x≤k+m+1)

theorem preserve (s : Bounds a c k m) (d : Close x y) (a' : Apart k m x) (b' : Apart k m y)
    (l : 3≤j) (u : j<a) (p : j%2=1) (g : P (3*a+j) ↔ P (3*a+j+1)) :
    let R := duo a c P (3*a+x) (3*a+y)
    R (3*a+j) ↔ R (3*a+j+1) := by
  have := s.sum; have := s.offset; have :=s.w
  unfold Close at d;unfold Apart at a' b'
  dsimp only
  rw [Nat.add_assoc (3*a) j] at g ⊢
  rw [pairRemains s (by omega) (by omega) (by omega) (by omega) l (by omega),
    pairRemains s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),g]
  apply and_congr_right;intro;omega

theorem stage (s : Bounds a c k m) (g : OpenOdd a c k m P)
    (l : 3≤x) (u : x≤a) (l' : 3≤y) (u' : y≤a)
    (px : P (3*a+x)) (py : cut a c P (3*a+x) (3*a+y))
    (odd : pop (duo a c P (3*a+x) (3*a+y)) (4*a+k+3) (5*a)%2=1)
    (sym : let R := duo a c P (3*a+x) (3*a+y)
           Pairs a k m R ∨ ∃ i, Fork a k m i R) :
    OpenOdd a c k m (duo a c P (3*a+x) (3*a+y)) ∧
      block a (duo a c P (3*a+x) (3*a+y))<block a P := by
  have := s.sum; have := s.offset; have :=s.l
  have eq : block a (duo a c P (3*a+x) (3*a+y)) + 2 = block a P := by
    unfold duo;have := drop s l u px; have := drop s l' u' py;omega
  have :=g.even
  exact ⟨⟨kept s.toSize g.f (by omega) (by omega),
    ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun t=>g.q2 t.1.1,fun z p=>g.t z p.1.1,
    ⟨⟨g.x1,by unfold D;omega⟩,by unfold D;omega⟩,sym,by omega,odd⟩,by omega⟩

theorem regular (s : Bounds a c k m) (g : OpenOdd a c k m P)
    (d : Close x y) (a' : Apart k m x) (b' : Apart k m y)
    (w : ∀ z, 4*a+k+3≤z → z<5*a → cut a c P (3*a+x) z → ¬D a c (3*a+y) z)
    (o : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=1)
    (px : P (3*a+x)) (py : cut a c P (3*a+x) (3*a+y)) :
    OpenOdd a c k m (duo a c P (3*a+x) (3*a+y)) ∧
      block a (duo a c P (3*a+x) (3*a+y))<block a P := by
  have := s.sum; have := s.offset; have :=s.l;have :=s.w;have :=s.odd
  have r (j : Nat) := preserve (j:=j) (P:=P) s d a' b'
  unfold Apart at a' b'
  have m' (z : Nat) := pairRemains (z:=z) (P:=P) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)
  refine stage s g (by omega) (by omega) (by omega) (by omega) px py ?_ ?_
  · rw [popEq (Q:=cut a c P (3*a+x)) (by
      intro z l u; exact ⟨fun t=>t.1,fun t=>⟨t,w z l u t⟩⟩)]
    exact o
  rcases g.paired with h|⟨i,h⟩
  · left
    refine ⟨fun j l u e=>r _ l (by omega) e (h.lo _ l u e),?_,?_⟩
    · intro j l u e; rw [Nat.add_assoc (3*a)];apply r _ (by omega) (by omega) (by omega)
      rw [←Nat.add_assoc];exact h.hi _ l u e
    intro z l u; exact (m' _ (by omega) (by omega)).mpr ⟨h.mid _ l u,by omega⟩
  obtain ⟨z,l,u,p⟩ := popPoint (show pop (cut a c P (3*a+x)) (4*a+k+3) (5*a) ≠ 0 by omega)
  have v := unique s g.f h l u p.1
  have :=h.lower;have :=h.upper
  have t:=w z l u p;have b:=p.2;unfold D at t b
  right
  refine ⟨i,h.lower,h.upper,h.even,?_,fun d=>h.low d.1.1,fun d=>h.high d.1.1,
    fun j l u e f=>r _ l (by omega) e (h.lo _ l u e f),?_⟩
  · intro j l u;exact (m' _ (by omega) (by omega)).mpr ⟨h.band _ l u,by omega⟩
  intro j l u e f;rw [Nat.add_assoc (3*a)];apply r _ (by omega) (by omega) (by omega)
  rw [←Nat.add_assoc];exact h.hi _ l u e f

#print axioms regular

end
end Screen.DuoPass.Y

