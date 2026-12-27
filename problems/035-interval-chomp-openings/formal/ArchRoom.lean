import ArchProfile
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Profile

structure Room (a c b : Nat) (P : Pos) : Prop extends Ready a c P where
  haveAt : ∀ x, 2*a≤x → x<b → P x

theorem frontRoom (r : Region a c) (p : 2*a≤b)
    (h : Front a c (Physical.Board a c) b P) : Room a c b P := by
  obtain ⟨l,t,w⟩:=r
  have r : Region a c:=⟨l,t,w⟩
  refine ⟨⟨⟨h.1, fun y q x g i d=>h.2.2 y q x g ((Gap.physicalD r).mpr ⟨i,d⟩)⟩,?_⟩,?_⟩
  · intro x i v;apply h.2.1 x (by omega)
    refine ⟨by omega,?_⟩
    rw [←Physical.monoid t,Interval.member r];omega
  intro x i v
  refine h.2.1 x v ⟨by omega,?_⟩
  rw [←Physical.monoid t,Interval.member r];omega

theorem Room.clear (s : Size a c k n) (h : Room a c b P) (w : 3*a<b) :
    ¬Early a c P := by
  have := s.sum;have := s.offset;have := s.big;have := s.wide;have e:=s.odd
  have l : Low P (2*a) (2*a+(n+1)) false := by
    intro y u _ _ m
    have f : y=2*a := by
      apply Nat.le_antisymm _ u
      exact Nat.le_of_not_gt fun z=>m _ (Nat.le_refl _) z (h.haveAt _ (Nat.le_refl _) (by omega))
    subst y;change (2*a)%2=0;omega
  have g : High P (2*a+k+1) (3*a) (odd a) := by
    intro y b₀ u _ m
    have f : y+1=3*a := by
      apply Nat.le_antisymm u
      exact Nat.le_of_not_gt fun z=>m (y+1) (by omega) z (h.haveAt _ (by omega) (by omega))
    rw [f,oddNat];omega
  rw [early s h.toReady l g,oddNat,bit1 (h.haveAt _ (by omega) w)]
  rintro ⟨⟨j,p⟩,v⟩
  obtain ⟨d,q,z,t,_⟩:=p
  rw [popfull (fun i u l=>h.haveAt _ (by omega) (by omega))] at z
  rw [popfull (fun i u l=>h.haveAt _ (by omega) (by omega))] at t
  change _%2=1 at t
  change (0+a%2+1)%2=0 at v
  omega

theorem yesPair (f : Room a c b P) (l : 2*a≤t) (v : t<b)
    (k : ¬D a c x t) (w : ¬D a c y t) :
    ink (duo a c P x y) t=true :=
  inkOn.mpr ⟨⟨f.haveAt _ l v,k⟩,w⟩

theorem noPair (z : D a c x t ∨ D a c y t) :
    ink (duo a c P x y) t=false :=
  offB.mpr fun q=>z.elim q.1.2 q.2

theorem Room.returned {p : List Tile} (s : Size a c k n) (t : Certified a k n p)
    (f : Room a c b P) (lo : 2*a≤x) (hi : 2*a≤y)
    (u : ∀ z, 4*a<z → D a c x z ∨ D a c y z)
    (q : accepts p 3 (duo a c P x y)) :
    Loss a c off (duo a c P x y) :=
  (lowerBoard s t ((f.toReady.keep s lo).keep s hi)
    (fun z h => Nat.le_of_not_gt fun v=>(u z v).elim h.1.2 h.2)).mp q

def Answer (a c : Nat) (P : Pos) (x y : Nat) : Prop :=
  P x ∧ cut a c P x y ∧ Loss a c off (duo a c P x y)
theorem Answer.flip (g : Answer a c P x y) (u : ¬D a c y x) : Answer a c P y x :=
  ⟨g.2.1.1,⟨g.1,u⟩,by rw [Interval.swapped];exact g.2.2⟩
theorem Answer.reject (g : Answer a c P x y) : ¬goodAt a c off P x :=
  fun v=>(Interval.recursion.mp v.2).2 ⟨y,g.2⟩
theorem Room.pairOn (f : Room a c b P) (l : 2*a≤x) (u : x<b)
    (j : 2*a≤y) (q : y<b) (d : ¬D a c x y) (p : Loss a c off (duo a c P x y)) :
    Answer a c P x y := ⟨f.haveAt _ l u,⟨f.haveAt _ j q,d⟩,p⟩

#print axioms Room.clear
#print axioms Room.returned
end
end Current.Wide.Arch

