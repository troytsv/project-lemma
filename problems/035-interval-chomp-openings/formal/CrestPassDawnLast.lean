import CrestPassDawnBranch
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem last (s : Bounds a c k m) (h : Shelf a c k m P) (full : Full a k m P)
    (start : Start a m m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have v : ∀ t, P t → 4*a≤t → t=4*a+k+m := by
    intro t d l;have :=h.cap _ d l
    apply Classical.byContradiction;intro e
    exact start.2.2.2 (m-1) (by omega) (by omega) (h.f.toReady.down s.toSize
      (by omega) d (by unfold D;omega))
  have cap (t) (p : P t) : t<4*a := by
    apply Nat.lt_of_not_ge;intro e;have :=v _ p e
    obtain ⟨x,l,u,q,w⟩:=popOther (by omega : 4*a+k+1≤t) (by omega : t<5*a) p h.high
    have :=v _ q (by omega);omega
  refine readBoard s.toSize s.e (by omega) h.f h.zero (fun _ p=>Nat.le_of_lt (cap _ p)) ?_ ?_
  · rw [pop0 (by intro y l u r;exact r (h.mid _ (by omega) (by omega)))];omega
  intro n q e z g
  rw [pop0 (by intro y l u r;exact r (h.mid _ (by omega) (by omega)))] at z
  simp [rim] at z;subst q
  have b (j) (l : 1≤j) (u : j<m) : joint a k P j=behindH := by
    refine behind (qOn (g _ l (by omega)) (onB.mpr (by rw [Nat.add_assoc];exact full _ l (by omega)))) ?_
    apply offB.mpr
    by_cases d : j=1
    · subst j;exact h.first
    exact start.2.2.2 _ (by omega) u
  have y : joint a k P m=solid := by
    have t:=qOn (g m (by omega) (by omega)) (onB.mpr (by rw [Nat.add_assoc];exact full _ (by omega) (by omega)))
    have o : (joint a k P m).q=true := onB.mpr start.2.2.1
    simp [restricted] at t;rcases t with r|r
    · exact r
    rw [r] at o;contradiction
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header,e,y,
    b _ (by omega) (by omega),b _ (by omega) (by omega),
    show openAt solid behindH behindH 7=197 by decide +kernel]
  exact voidRead n (by omega) (fun j l u=>b _ l (by omega))

def Sunny (a k m : Nat) (P : Board) := Full a k m P ∧
  ∃ i, Start a m i P ∧ (i%2=1 ∨ i=m)

theorem shiny (s : Bounds a c k m) (h : Shelf a c k m P)
    (v : Sunny a k m P) : Loss a c off P := by
  obtain ⟨f,i,g,h₀|rfl⟩:=v
  · obtain ⟨l,u,p,z⟩:=g
    refine rise s h (i:=i) ⟨⟨by omega,u,h₀,p,?_⟩,f⟩
    intro j a b
    by_cases d : j=1
    · subst j;exact h.first
    exact z _ (by omega) b
  exact last s h f g

#print axioms shiny
end Dawn

end
end Screen.DuoPass.FifthHigh
