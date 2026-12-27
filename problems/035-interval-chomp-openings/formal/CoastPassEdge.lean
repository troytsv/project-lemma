import CoastPassLast
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000

def Edge (a x : Nat) (p q : Prop) :=
  (x=a ∧ (p ↔ q)) ∨ ((x=a-2 ∨ x=a-1) ∧ ¬p ∧ q)

def rest (a n x : Nat) (p q : Prop) (t : Nat) :=
  (x≠a ∨ t≠0) ∧ band n p q t

def FrontEdge (a n x : Nat) (P : Board) :=
  Edge a x (high a P (n-2)) (high a P (n-1))

theorem select (s : Bounds a c k n) (h : earlier a c n P) (g : Simple a c k n)
    (v : k<x) (u : x≤a) (p : goodAt a c off P (4*a+x)) :
    FrontEdge a n x P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases y : x=a
  · subst x
    refine .inl ⟨rfl,?_⟩
    apply Classical.byContradiction;intro m
    exact ((splitA s h g m).flip (by unfold D;omega)).reject p
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤x)
  let i:=j-(1-j%2)
  have t : ¬(i=n-1 → high a P (n-2)) := by
    intro d
    exact ((crossA s h g (i:=i) (j:=j) (by unfold i;omega) (by unfold i;omega)
      (by unfold i;omega) d).flip (by unfold D i;omega)).reject p
  have m : i=n-1 := Classical.byContradiction fun d=>t (fun v=>False.elim (d v))
  have l : n-1≤j := by unfold i at m;omega
  have r : ¬high a P (n-2) :=fun z=>t (fun _=>z)
  refine .inr ⟨by omega,r,?_⟩
  apply Classical.byContradiction;intro d
  exact ((bareA s h g l (by omega) r d).flip (by unfold D;omega)).reject p

theorem force (s : Bounds a c k n) (h : earlier a c n P)
    (r : high a P (a+t)) (v : i≤t) (u : t≤k+i) : high a P i := by
  have :=s.sum
  exact h.2.2 _ r (5*a+i) (fullAfter s.region (by omega : 2*a≤5*a) i)
    (by unfold D;omega)

theorem endCut (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (d : t<n) : high a P t ∧ kept a k x t ↔
      rest a n x (high a P (n-2)) (high a P (n-1)) t := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : x=a ∨ x=a-2 ∨ x=a-1 :=g.elim (fun u=>.inl u.1) (fun u=>.inr u.1)
  rw [partialRow s h d,and_comm]
  unfold kept rest
  apply and_congr_left;intro;omega

theorem firstNoC (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (v : n≤j) (u : j≤k+1)
    (prior : ∀ i, n≤i → i<j → ¬high a P i) (r : high a P (a+t))
    (b : kept a k x (a+t)) (d : kept a k (j+1) (a+t)) : False := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  unfold kept at b d
  rcases g with ⟨e,_⟩|⟨e,p,_⟩
  · exact prior n (by omega) (by omega) (force s h r (by omega) (by omega))
  exact p (force s h r (by omega) (by omega))

#print axioms select
#print axioms firstNoC
end
end Screen.Coast
