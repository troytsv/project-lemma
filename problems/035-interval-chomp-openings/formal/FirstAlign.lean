import OddTop
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

def firstHigh (a r : Nat) (P : Board) (j : Nat) :=
  r≤j ∧ j<a ∧ T a P j ∧ ∀ t, r≤t → t<j → ¬T a P t

theorem at0 (a r) (P : Board) : left a P 0=0 ∧ right a r P 0=high a r P :=
  ⟨rfl,rfl⟩

theorem vanishR (_s : Range a c r) (k : a≤r+x) : right a r P x=0 :=
  pop0 (by intro _ _ _; omega)

theorem oddCut (s : Full a c r Q) (e : bot a Q%2=1) (w : Loss a c off Q)
    (u : x≤r) : ¬(left a Q x%2=0 ∧ right a r Q x%2=0) := by
  intro t
  have := s.space
  exact (recursion.mp w).2 ⟨x,s.core _ u,(testA s.toField u (by omega) (s.core _ u)).mpr
    (.inl ⟨e,t⟩)⟩

theorem oddCounts (s : Full a c r Q) (e : bot a Q%2=1) (w : Loss a c off Q) :
    low a r Q%2=1 ∧ high a r Q%2=1 := by
  have := s.short
  have v := oddCut s e w (x:=r) (by omega)
  have u := oddCut s e w (x:=0) (by omega)
  have := at0 a r Q
  have := vanishR (P:=Q) (x:=r) s.toRange (by omega)
  have : left a Q r=low a r Q := rfl
  omega

theorem rightDrop (p : T a P j) (d : r≤j) (h : j<a)
    (v : ∀ t, r≤t → t<j → ¬T a P t) :
    right a r P (j-r+1)+1=high a r P := by
  unfold right high
  rw [show r+(j-r+1)=j+1 by omega,
    Gap.add _ (l:=r) (j:=j+1) (r:=a) (by omega) (by omega),
    popSingle (x:=j) d (by omega) p (by
      intro i l u q; have : j≤i := Nat.le_of_not_gt fun k => v i l k q; omega)]
  omega

theorem align (s : Full a c r P) (g : ok a r P) (t : Full a c r Q)
    (e : bot a Q%2=1) (w : Loss a c off Q) (same : sameL a r P Q)
    (b0 : first a r Q b) (f : firstHigh a r Q j) (z : firstHigh a r P j) :
    j=b+r := by
  obtain ⟨d,h,p,k⟩ := f
  obtain ⟨m,n⟩ := oddCounts t e w
  have l := same.counts
  have g1 := g.1
  have q := leftStart b0
  have u := b0.1
  have := s.short
  have := s.space
  have := s.er
  by_cases smaller : b+r<j
  · have qa : pair a r Q (b+1) :=
      ⟨by omega,by rw [rightStart d h p k _ (by omega)]; exact n⟩
    by_cases nb : b%2=1
    · exact False.elim ((recursion.mp w).2 ⟨b+1,t.core _ (by omega),
        (testA t.toField (by omega) (by omega) (t.core _ (by omega))).mpr
        (.inr ⟨qa,b,b0,by omega⟩)⟩)
    have qp : pair a r P (b+1) := by
      unfold pair
      rw [← same.prefix (x:=b+1) (by omega),rightStart z.1 z.2.1 z.2.2.1 z.2.2.2 _ (by omega)]
      omega
    exact False.elim (g.2.1 ⟨b+1,b,by omega,qp,same.head b0,by omega⟩)
  by_cases large : j<b+r
  · have rd := rightDrop p d h k
    have ld : left a Q (j-r+1)=0 := pop0 fun i _ m => b0.2.2 i (by omega)
    exact False.elim (oddCut t e w (x:=j-r+1) (by omega) (by omega))
  omega

theorem notOne (s : Full a c r P) (g : ok a r P)
    (f : first a r P b) (z : firstHigh a r P (b+r)) (even : b%2=0) :
    low a r P≠1 := by
  intro eq
  obtain ⟨l,u,p,k⟩ := z
  obtain ⟨j,d,h,t,v⟩ := Gap.popmax (show high a r P≠0 by have := g.1; omega)
  have lt : j≤b+r := by
    apply Nat.le_of_not_gt; intro gt
    have := s.short
    have w : pair a r P (j-r) := by
      unfold pair
      rw [oneLeft eq f (by omega) (by omega),lastOne h d t v]
      exact ⟨rfl,rfl⟩
    exact g.2.1 ⟨j-r,b,by omega,w,f,even⟩
  have cnt : high a r P=1 := by
    refine popSingle l u p ?_
    intro i a0 e q
    have : i≤j := Nat.le_of_not_gt fun h => v _ h e q
    have : b+r≤i := Nat.le_of_not_gt fun h => k _ a0 h q
    omega
  rw [Nat.add_comm b r] at u p
  exact g.2.2 ⟨eq,cnt,b,f,even,u,p⟩
end
end Layers
