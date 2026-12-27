import DuoPassGap
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

set_option maxHeartbeats 1800000

def emptyMove (a m i x : Nat) :=
  if 5*a<x then 3*a+i+1
  else if x=4*a+1 then 4*a+m+1
  else if x=4*a+2 then 4*a
  else if 4*a<x then 4*a+1
  else if (x-3*a)%2=0 then 3*a+1
  else if x<3*a+i then 3*a+m+i
  else 5*a+1

structure EmptyChecks (a c m i : Nat) : Prop where
  exits : ∀ x, 4*a-m≤x → x≤4*a → ¬Loss a c off (cut a c (ground a c i) x)
  replies : ∀ x, bandMove a m x → ground a c i x →
    (x>4*a ∨ x≤3*a+i ∨ (x-3*a)%2=0) →
    Loss a c off (duo a c (ground a c i) x (emptyMove a m i x))
  gaps : ∀ j, i<j → j<m → j%2=1 → GapChecks a c m i j

theorem looseRange (p : loose a c i x) :
    ground a c i x ∨ (5*a+1≤x ∧ x<5*a+i) := by
  rcases p with w|w|w
  · exact .inl ⟨w.1,w.2.1,w.2.2.1⟩
  · exact .inr w
  exact False.elim (w.elim id id)

theorem looseEq (s : Params a c r m) (v : slot m i) (h : 4≤i) (e : bandMove a m x)
    (g : ground a c i x) (k : x>4*a ∨ x≤3*a+i ∨ (x-3*a)%2=0) :
    cut a c (loose a c i) x (emptyMove a m i x) ∧
    duo a c (loose a c i) x (emptyMove a m i x) =
    duo a c (ground a c i) x (emptyMove a m i x) := by
  have := s.cm; have := s.length; have := s.away; have := s.em
  unfold slot at v; unfold bandMove at e
  have t := g.1
  have b : 2*a≤emptyMove a m i x ∧ emptyMove a m i x<5*a ∧
      emptyMove a m i x≠4*a+i ∧ ¬D a c x (emptyMove a m i x) := by
    unfold emptyMove D; repeat' split
    all_goals omega
  refine ⟨⟨.inl ⟨b.2.1,?_,b.2.2.1,b.2.2.1⟩,b.2.2.2⟩,?_⟩
  · rw [show emptyMove a m i x=2*a+(emptyMove a m i x-2*a) by have := b.1; omega]
    exact fullAfter (complete s) (by omega) _
  funext y; apply propext
  constructor
  · rintro ⟨⟨p,d⟩,z⟩
    rcases looseRange p with p|p
    · exact ⟨⟨p,d⟩,z⟩
    unfold D at d z; unfold emptyMove at z
    repeat' split at z
    all_goals omega
  rintro ⟨⟨p,d⟩,z⟩
  exact ⟨⟨.inl ⟨p.1,p.2.1,p.2.2,p.2.2⟩,d⟩,z⟩

theorem empty (s : Params a c r m) (large : 10≤m) (v : slot m i) (h : 4≤i) (g : EmptyChecks a c m i) :
    Loss a c off (board a c i i 1 i nil nil) := by
  have := s.cm; have := s.length; have := s.away; have := s.em
  have q := v
  unfold slot at q
  change Loss a c off (loose a c i)
  apply recursion.mpr
  refine ⟨fun z => z,?_⟩
  rintro ⟨x,p,w⟩
  by_cases d : x≤3*a ∨ 3*a+m<x ∧ x<4*a-m
  · exact lowAttack s large (looseHold s v h) d ⟨p,w⟩
  by_cases u : 4*a-m≤x ∧ x≤4*a
  · have z : cut a c (loose a c i) x=cut a c (ground a c i) x := by
      funext y; apply propext
      constructor
      · rintro ⟨t,k⟩
        rcases looseRange t with t|t
        · exact ⟨t,k⟩
        unfold D at k; omega
      rintro ⟨t,k⟩
      exact ⟨.inl ⟨t.1,t.2.1,t.2.2,t.2.2⟩,k⟩
    exact g.exits _ u.1 u.2 (z ▸ w)
  have b : bandMove a m x := by unfold bandMove; omega
  rcases looseRange p with t|t
  · by_cases k : x>4*a ∨ x≤3*a+i ∨ (x-3*a)%2=0
    · have z := looseEq s v h b t k
      exact reject w z (g.replies _ b t k)
    have y : cut a c (loose a c i) x (5*a+1) :=
      ⟨.inr (.inl (by omega)),by unfold D; unfold bandMove at b; omega⟩
    unfold bandMove at b
    let j:=x-3*a
    have z := gap s v h (j:=j) (by unfold j; omega) (by unfold j; omega)
      (g.gaps j (by unfold j; omega) (by unfold j; omega) (by unfold j; omega))
      (b:=1) (by omega) (by omega)
    rw [show 3*a+j=x by unfold j; omega] at z
    exact (recursion.mp w).2 ⟨_,y,z⟩
  have y : cut a c (loose a c i) x (3*a+(i+1)) :=
    ⟨.inl ⟨by omega,fullAfter (complete s) (by omega) _,by omega,by omega⟩,by unfold D; omega⟩
  have z := gap s v h (j:=i+1) (by omega) (by omega)
    (g.gaps _ (by omega) (by omega) (by omega)) (b:=x-5*a) (by omega) (by omega)
  rw [show 5*a+(x-5*a)=x by omega,Layers.swap] at z
  exact (recursion.mp w).2 ⟨_,y,z⟩

#print axioms empty

end
end Screen.DuoPass

