import DuoPassTwo
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

/-- No unbounded optional set in these four return families. -/
structure Next (a c m : Nat) : Prop where
  empty : ∀ i, slot m i → 4≤i → Loss a c off (board a c i i 1 i nil nil)
  first : ∀ i j, slot m i → 4≤i → 6*a+i-m≤j → j<6*a-1 →
    Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil)
  one : ∀ i, slot m i → 4≤i → Loss a c off (board a c i 1 0 1 (atPt (6*a-1)) (atPt (6*a)))
  two : ∀ i, slot m i → 4≤i → Loss a c off (board a c i 2 0 2 (atPt (6*a-1)) nil)

theorem single (s : Params a c r m) (g : Next a c m)
    (Q : Board) (v : slot m i) (d : 4≤i)
    (p : Loss a c off (start a c m i Q)) :
    zs a m i Q=atPt (6*a-1) := by
  have := s.length; have := s.away; have := s.size
  by_cases e : pop (zs a m i Q) (6*a+i-m) (6*a)=0
  · have w : zs a m i Q=nil := by
      funext y; apply propext
      apply iff_false_intro; intro h
      have t := monoPop (l:=6*a+i-m) (zs a m i Q) (show y+1≤6*a by have := h.2.1; omega)
      rw [pop,ite_eq_left h.1,bit1 h] at t
      omega
    have b := bzero s v Q
    rw [w] at b
    exact False.elim (reject p b (g.empty i v d))
  obtain ⟨j,l,u,k,f⟩ := popMin e
  have n (y) (h : zs a m i Q y) : j≤y := Nat.le_of_not_gt (fun t => f _ h.1 t h)
  by_cases z : j<6*a-1
  · refine False.elim (reject p (second s v Q (x:=j+1-5*a) (by omega)
      (by omega) (by omega) ?_ ?_) (g.first i j v d l z))
    · intro y
      constructor
      · rintro ⟨q,h⟩
        have := n _ q; have := q.2.1
        unfold atPt; omega
      intro yj; unfold atPt at yj; subst y
      exact ⟨k,.inl (by omega)⟩
    intro y
    exact iff_false_intro (fun h => by have := h.1.2.1; omega)
  funext y; apply propext
  constructor
  · intro h
    have := n _ h; have := h.2.1
    unfold atPt; omega
  intro e; unfold atPt at e; rwa [show y=j by omega]

theorem next (s : Params a c r m) (g : Next a c m)
    (Q : Board) (i) (v : slot m i) (d : 4≤i)
    (p : Loss a c off (cut a c (seed a c m Q) (4*a+i))) :
    ¬Q r ∧ Q (r+1) ∧ ¬Q (r+2) ∧ Q (r+3) := by
  rw [root s v] at p
  change Loss a c off (start a c m i Q) at p
  have z := single s g Q v d p
  have := s.length; have := s.away; have := s.size
  rw [←hasZ s v Q (Or.inl rfl),←hasZ s v Q (Or.inr rfl),z,
    ←hasC s v Q (Or.inl rfl),←hasC s v Q (Or.inr rfl)]
  rw [show base a m+(r+2)=6*a by unfold base; omega,
    show base a m+(r+3)=6*a+1 by unfold base; omega]
  have trim (x) (u : x<i) (y) :
      (zs a m i Q y ∧ (y<5*a+x ∨ 6*a+x-m≤y)) ↔ atPt (6*a-1) y := by
    rw [z]
    exact ⟨And.left,fun h => ⟨h,.inr (by unfold atPt at h; unfold slot at v; omega)⟩⟩
  have h : ¬cs a m i Q (6*a) := by
    intro y
    refine reject p (second s v Q (x:=1) (by omega) (by omega) (by omega)
      (trim 1 (by omega)) ?_) (g.one i v d)
    intro t
    constructor
    · rintro ⟨k,b⟩; have := k.1; unfold atPt; omega
    intro l; unfold atPt at l; subst t; exact ⟨y,by omega⟩
  refine ⟨by unfold atPt base; omega,by unfold atPt base; omega,h,?_⟩
  apply Classical.byContradiction; intro u
  refine reject p (second s v Q (x:=2) (by omega) (by omega) (by omega)
    (trim 2 (by omega)) ?_) (g.two i v d)
  intro y
  apply iff_false_intro
  rintro ⟨k,l⟩
  have := k.1
  rcases show y=6*a ∨ y=6*a+1 by omega with e|e
  · exact h (e ▸ k)
  exact u (e ▸ k)

#print axioms single
#print axioms next

end
end Screen.DuoPass

