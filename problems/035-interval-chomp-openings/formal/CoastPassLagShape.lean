import CoastPassTandemEven
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {u v w : Nat}

def link (k n i j z : Nat) : Prop :=
  (3≤z ∧ z<j ∧ z%2=1) ∨ (j<z ∧ z<i ∧ z%2=0) ∨ (i<z ∧ z<n ∧ z%2=1) ∨
  (k+i+2≤z ∧ z≤k+n ∧ (z-k)%2=0)

/-- Both exposed intervals have odd size. The last Y index n+1 is B0. -/
structure Strip (a c k n i j u v w : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  q2 : P (3*a+2)
  l : j<i
  m : i≤n
  r : i≤v
  o : j%2=1
  e : i%2=0
  ul : 3≤u
  un : u≤j
  vn : v<w
  wn : w≤n+2
  uo : u%2=1
  ve : v%2=0
  we : w%2=0
  low : ¬P (3*a+j)
  high : ¬P (3*a+i)
  pair : ∀ z, link k n i j z → (P (3*a+z) ↔ P (3*a+(z+1)))
  mid : ∀ z, n<z → z≤k → P (3*a+z)
  top : ∀ z, 1≤z → (P (4*a+z) ↔ 2≤z ∧ z<u ∨ k+v<z ∧ z<k+w)
  d : pop (CrestPass.hole a P) 1 (a+1)%2=0

theorem Strip.same (sz : Bounds a c k n) (h : Strip a c k n i j u v w P) :
    P (4*a) ↔ P (3*a+k+n) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  by_cases b : i+2≤n
  · have g :=h.pair (k+n) (.inr (.inr (.inr (by omega))))
    rw [show 3*a+(k+n+1)=4*a by omega,←Nat.add_assoc] at g
    exact g.symm
  have q :=(h.top a (by omega)).mpr (by omega)
  rw [show 4*a+a=5*a by omega] at q
  have more (z) (l : 3*a+k+n≤z) (r : z≤4*a) : P z := by
    have d:=(Gap.physicalD sz.region).mp (show D a c z (5*a) by unfold D;omega)
    exact h.f.ok.2 _ q _ (prepared sz z (by omega)) d.1 d.2
  exact iff_of_true (more _ (by omega) (by omega)) (more _ (by omega) (by omega))

theorem Strip.oddPair (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (z : Nat) (l : 3≤z) (b : z≤n ∨ k+i+2≤z ∧ z≤a)
    (q : P (3*a+z)) :
    ∃ y, link k n i j y ∧ (z=y ∨ z=y+1) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  have ne : z≠i := fun p=>h.high (p ▸ q)
  have ne' : z≠j := fun p=>h.low (p ▸ q)
  by_cases t : link k n i j z
  · exact ⟨_,t,.inl rfl⟩
  exact ⟨z-1,by unfold link at *;omega,by omega⟩

theorem Strip.topShape (_sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (x : Nat) (r : 4*a<x) :
    P x ↔ 4*a+2≤x ∧ x<4*a+u ∨ 4*a+k+v<x ∧ x<4*a+k+w := by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  rw [h.top _ (by omega)];omega

theorem stripCount (P : Board) {l r b t : Nat} (g : l≤b) (e : b≤t) (d : t≤r)
    (m : ∀ z, l≤z → z<r → (P z ↔ b≤z ∧ z<t)) : pop P l r = t-b := by
  rw [Rim.popAdd _ g (by omega),pop0 (l:=l) (by intro z x y;rw [m z x (by omega)];omega),
      Rim.popAdd _ e d,popfull (by intro z x y;rw [m z (by omega) (by omega)];omega),
      pop0 (by intro z x y;rw [m z (by omega) (by omega)];omega),Nat.add_zero,Nat.zero_add]

#print axioms Strip.same
#print axioms Strip.oddPair
end
end Screen.Coast.Narrow.Tandem
