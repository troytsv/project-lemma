import CoastPassEdge
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


def First (a c k n : Nat) :=
  ∀ x p q, Edge a x p q → ∀ j, n≤j → j≤k+1 →
    Loss a c off (back a c x (j+1) (fun t=>rest a n x p q t ∨ t=j))

theorem sweep (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (z : First a c k n) (v : n≤j) (u : j≤k+1) (pos : high a P j)
    (prior : ∀ i, n≤i → i<j → ¬high a P i) :
    Answer a c P (4*a+x) (4*a+(j+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : x=a ∨ x=a-2 ∨ x=a-1 :=g.elim (fun u=>.inl u.1) (fun u=>.inr u.1)
  refine frontA s h (by omega) (by omega) (by omega) (by omega)
    ?_ (z x _ _ g j v u)
  intro t
  rw [←and_assoc]
  by_cases e : t<n
  · rw [endCut s h g e,and_iff_left (by unfold kept;omega),or_iff_left (by omega : t≠j)]
  have d : ¬rest a n x (high a P (n-2)) (high a P (n-1)) t := by
    rintro ⟨_,p|⟨p,_⟩|⟨p,_⟩⟩ <;> omega
  rw [or_iff_right d]
  constructor
  · rintro ⟨⟨pt,b₀⟩,k₀⟩
    by_cases m : t<a
    · have w : ¬t<j := fun w=>prior _ (by omega) w pt
      unfold kept at k₀;omega
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a≤t)
    exact False.elim (firstNoC s h g v u prior pt b₀ k₀)
  rintro rfl
  exact ⟨⟨pos,by unfold kept;omega⟩,by unfold kept;omega⟩

theorem empty (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (z : First a c k n) (p : goodAt a c off P (4*a+x)) :
    ∀ t, n≤t → t≤k+1 → ¬high a P t := by
  have d : ¬∃ j, n≤j ∧ j≤k+1 ∧ high a P j := by
    rintro ⟨j,l,u,b⟩
    have ne : pop (high a P) n (k+2)≠0 := by
      have m:=monoPop (high a P) (l:=n) (by omega : j+1≤k+2)
      rw [pop,ite_eq_left l,bit1 b] at m
      omega
    obtain ⟨t,v,w,e,r⟩:=popMin ne
    exact (sweep s h g z v (by omega) e r).reject p
  exact fun t l u b=>d ⟨t,l,u,b⟩

def remnant (a k x : Nat) (P : Board) : Board :=
  fun t=> k+2≤t ∧ t<x ∧ high a P t

theorem remains (s : Bounds a c k n) (h : earlier a c n P) (g : FrontEdge a n x P)
    (v : ∀ t, n≤t → t≤k+1 → ¬high a P t) (t : Nat) :
    high a P t ∧ kept a k x t ↔
      rest a n x (high a P (n-2)) (high a P (n-1)) t ∨ remnant a k x P t := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : x=a ∨ x=a-2 ∨ x=a-1 :=g.elim (fun u=>.inl u.1) (fun u=>.inr u.1)
  by_cases e : t<n
  · rw [endCut s h g e,or_iff_left (show ¬remnant a k x P t by
      intro p;have :=p.1;omega)]
  have d : ¬rest a n x (high a P (n-2)) (high a P (n-1)) t := by
    rintro ⟨_,p|⟨p,_⟩|⟨p,_⟩⟩ <;> omega
  rw [or_iff_right d]
  unfold kept
  constructor
  · rintro ⟨pt,m,r,u⟩
    have w : ¬t≤k+1 := fun w=>v _ (by omega) w pt
    by_cases f : t<x
    · exact ⟨by omega,f,pt⟩
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : a≤t)
    exact False.elim (v n (by omega) (by omega) (force s h pt (by omega) (by omega)))
  rintro ⟨d,l,p⟩;exact ⟨p,by omega⟩

#print axioms sweep
#print axioms remains
end
end Screen.Coast
