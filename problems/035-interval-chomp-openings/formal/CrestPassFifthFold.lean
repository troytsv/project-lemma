import CrestPassFifthMate
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


def grid (a k m b : Nat) (P : Board) : Board := fun x =>
  (∃ t, 3≤t ∧ t<b ∧ t%2=1 ∧ P (4*a+t) ∧ x=4*a+t-1) ∨
  (∃ t, b<t ∧ t<m ∧ t%2=1 ∧ x=4*a+t) ∨
  (∃ t, b+3≤t ∧ t<m ∧ t%2=1 ∧ x=4*a+k+t)

structure Zig (a k m b : Nat) (P : Board) : Prop where
  parity : b%2=0
  lo : 2≤b
  hi : b≤m
  prefixBit : ∀ t, 3≤t → t<b → t%2=1 → P (4*a+t) → 4≤t ∧ P (4*a+(t-1))
  rear : ∀ t, b<t → t<m → t%2=1 → (P (4*a+t) ↔ P (4*a+(t+1)))
  far : ∀ t, b+3≤t → t<m → t%2=1 → (P (4*a+k+t) ↔ P (4*a+k+(t+1)))

theorem Zig.bands (s : Size a c k m) (h : Zig a k m b P) :
    Bands a (grid a k m b P) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=h.lo;have :=h.hi
  constructor
  · intro i t
    rcases t with ⟨j,x,y,z,p,w⟩|⟨j,x,y,z,w⟩|⟨j,x,y,z,w⟩
    · have := h.prefixBit _ x y z p;omega
    · omega
    omega
  intro i j t u
  rcases t with ⟨r,_,_,_,_,_⟩|⟨r,_,_,_,_⟩|⟨r,_,_,_,_⟩ <;>
    rcases u with ⟨q,_,_,_,_,_⟩|⟨q,_,_,_,_⟩|⟨q,_,_,_,_⟩ <;> omega

theorem Zig.pairs (h : Zig a k m b P) : Pairs P (grid a k m b P) := by
  intro i u
  rcases u with ⟨j,x,y,z,p,rfl⟩|⟨j,x,y,z,rfl⟩|⟨j,x,y,z,rfl⟩
  · rw [show 4*a+j-1+1=4*a+j by omega,show 4*a+j-1=4*a+(j-1) by omega]
    exact iff_of_true (h.prefixBit j x y z p).2 p
  · exact h.rear _ x y z
  exact h.far _ x y z

theorem Zig.rest {Q : Board} (h : Zig a k m b P) (sub : ∀ i, Q i → P i)
    (g : Pairs Q (grid a k m b P)) : Zig a k m b Q := by
  refine ⟨h.parity,h.lo,h.hi,?_,?_,?_⟩
  · intro i l u o p
    have t:=h.prefixBit _ l u o (sub _ p)
    have d:=g (4*a+(i-1)) (.inl ⟨_,l,u,o,sub _ p,by omega⟩)
    rw [show 4*a+(i-1)+1=4*a+i by omega] at d
    exact ⟨t.1,d.mpr p⟩
  · exact fun i l u o => g _ (.inr (.inl ⟨_,l,u,o,rfl⟩))
  exact fun i l u o => g _ (.inr (.inr ⟨_,l,u,o,rfl⟩))

theorem Zig.fold (s : Size a c k m) (e : m%2=0) (h : Zig a k m b P) :
    Fold a k m P := by
  have :=s.offset; have :=s.sum; have :=s.odd;have :=h.lo;have :=h.parity
  intro i l u j w t p f o
  have y : b≤j := by
    by_cases d : j<b
    · obtain ⟨z,q⟩:=h.prefixBit _ w d o p
      exact False.elim (f (j-1) (by omega) (by omega) q)
    omega
  by_cases d : i%2=0
  · right
    apply Rim.evenBlock (by omega)
    intro x y v
    unfold Adj at v
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤x)
    rw [show y=4*a+k+(r+1) by omega]
    exact h.far _ (by omega) (by omega) (by omega)
  left
  rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega)]
  rw [pop0 (l:=4*a+3) (r:=4*a+j) (by
    intro x z v
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
    exact f r (by omega) (by omega)),Nat.zero_add]
  apply Rim.evenBlock (by omega)
  intro x y v
  unfold Adj at v
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  rw [show y=4*a+(r+1) by omega]
  exact h.rear _ (by omega) (by omega) (by omega)

#print axioms Zig.fold
#print axioms Zig.bands
#print axioms Zig.rest

end
end Screen.DuoPass.FifthHigh
