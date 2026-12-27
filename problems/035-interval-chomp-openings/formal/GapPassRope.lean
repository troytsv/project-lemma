import GapPassBoxPlay
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass
variable {g b u v : Nat}

def Rope (g r k n x y : Nat) :=
  (2≤x ∧ x<g ∧ x%2=0 ∧ y=x+1) ∨
  (g<x ∧ x<r-1 ∧ x%2=1 ∧ y=x+1) ∨
  (k+r+4≤x ∧ x≤k+n ∧ x%2=k%2 ∧ y=x+1) ∨
  (x=r-1 ∧ y=k+r+3)

structure Single (a c k n g r b : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  bound : 2≤b ∧ b≤g ∧ g<r ∧ r+2≤n
  ev : b%2=0 ∧ g%2=0 ∧ r%2=0
  q0 : P (3*a)
  q1 : P (3*a+1)
  qg : ¬P (3*a+g)
  qr : ¬P (3*a+r)
  hh : ¬P (3*a+(k+r+2))
  band : ∀ z, r<z → z≤k+r+1 → P (3*a+z)
  ropes : ∀ x y, Rope g r k n x y → (P (3*a+x) ↔ P (3*a+y))
  holes : pop (CrestPass.hole a P) 1 (a+1)%2=1
  top : ∀ z, 1≤z → (P (4*a+z) ↔ z<b ∨ z=k+r+1)

theorem noCross (s : Bounds a c k n) (l : 2≤g) (e : g%2=0) (w : g<r)
    (d : r%2=0) (h : r+2≤n) (p : Rope g r k n x y)
    (q : Rope g r k n u v) : (u≠x ∧ u≠y) ↔ (v≠x ∧ v≠y) := by
  have :=s.w;have :=s.l
  unfold Rope at p q
  rcases p with p|p|p|p <;> rcases q with q|q|q|q <;> omega

variable (s : Bounds a c k n) (b₀ : Single a c k n g r b P)
include s b₀
theorem Single.partition (l : 2≤x) (w : x≤a) (p : P (3*a+x)) :
    (r<x ∧ x≤k+r+1) ∨ (∃ y, Rope g r k n x y) ∨ (∃ y, Rope g r k n y x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=b₀.bound;have :=b₀.ev
  have ng : x≠g:=by rintro rfl;exact b₀.qg p
  have nr : x≠r:=by rintro rfl;exact b₀.qr p
  have nh : x≠k+r+2:=by rintro rfl;exact b₀.hh p
  by_cases h : r<x ∧ x≤k+r+1
  · exact .inl h
  right
  by_cases e : x=r-1
  · exact .inl ⟨k+r+3,by unfold Rope;omega⟩
  by_cases e' : x=k+r+3
  · exact .inr ⟨r-1,by unfold Rope;omega⟩
  by_cases a : x<g
  · by_cases t:x%2=0
    · exact .inl ⟨x+1,.inl ⟨l,a,t,rfl⟩⟩
    exact .inr ⟨x-1,.inl (by omega)⟩
  by_cases z:x<r
  · by_cases t:x%2=1
    · exact .inl ⟨x+1,.inr (.inl (by omega))⟩
    exact .inr ⟨x-1,.inr (.inl (by omega))⟩
  by_cases t:x%2=k%2
  · exact .inl ⟨x+1,.inr (.inr (.inl (by omega)))⟩
  exact .inr ⟨x-1,.inr (.inr (.inl (by omega)))⟩

theorem Single.step (d : Rope g r k n x y) (p : P (3*a+x)) :
    Single a c k n g r (min x b) (duo a c P (3*a+x) (3*a+y)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=b₀.bound;have :=b₀.ev
  have q:=(b₀.ropes _ _ d).mp p
  have w:=d;unfold Rope at w
  have d₀ : 2≤x ∧ x<y ∧ y≤a ∧ (x<r ∨ k+r+2<x) ∧ (y<r ∨ k+r+2<y) := by omega
  have e : min x b%2=0 := by omega
  have t:=Narrow.toggle (a:=a) (by omega) (by omega) p c
  have h:=Narrow.toggle (a:=a) (by omega) (by omega) (show cut a c P (3*a+x) (3*a+y) from ⟨q,by unfold D;omega⟩) c
  clear w
  refine ⟨CrestPass.kept s.toSize b₀.f (by omega) (by omega),by omega,by omega,
    ⟨⟨b₀.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨b₀.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    fun p=>b₀.qg p.1.1,fun p=>b₀.qr p.1.1,fun p=>b₀.hh p.1.1,
    fun j l u=>⟨⟨b₀.band _ l u,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩
  · intro u v z
    have m:=noCross s (by omega) (by omega) (by omega) (by omega) (by omega) d z
    have v₀ : 2≤u ∧ u<v ∧ v≤a:=by unfold Rope at z;omega
    have h (j) (w:j≤a): duo a c P (3*a+x) (3*a+y) (3*a+j) ↔ P (3*a+j) ∧ j≠x ∧ j≠y := by
      unfold duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
    rw [h u (by omega),h v (by omega),b₀.ropes _ _ z,m]
  · unfold duo;have :=b₀.holes;omega
  intro z l
  unfold duo cut D;rw [b₀.top z l];omega
#print axioms Single.partition
#print axioms Single.step
end
end Screen.Coast.GapPass
