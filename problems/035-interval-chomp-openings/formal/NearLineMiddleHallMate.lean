import NearLineMiddleHallSplit
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem subsetMate (h : HallMate a m P) (sub : ∀ i, i<r → Q (2*a+i) → P (2*a+i))
    (back : ∀ i, i<r → Q (2*a+i) → ∀ j, j<i → P (2*a+j) → Q (2*a+j))
    (l : r≤m) : HallMate a r Q := by
  obtain ⟨f,v⟩ := h
  refine ⟨f,?_⟩
  intro i i0 ir p e
  obtain ⟨j,g,w,k⟩ := v i i0 (by omega) (sub _ ir p) e
  exact ⟨j,g,back i ir p _ j w,fun y l' r' q => k y l' (by omega) (sub y r' q)⟩

theorem partner (s : Size a c) (u : Even a c P) (l : m≤c-2)
    (h : HallMate a m P) (v : 2*a≤x) (p : P x) :
    ∃ y, 2*a≤y ∧ P y ∧ y≠x ∧ HallMate a m (duo a c P x y) := by
  have := s.width; have := s.offset
  obtain ⟨f,k⟩ := h
  let req (i : Nat) := 0<i ∧ i<m ∧ P (2*a+i) ∧ i%2=0
  have fire (i : Nat) (w : req i) := k i w.1 w.2.1 w.2.2.1 w.2.2.2
  have build (y : Nat) (r : 2*a≤y) (q : P y) (ne : y≠x)
      (ok : ∀ i, req i → 2*a+i≠y → 2*a+f i≠x ∧ 2*a+f i≠y) :
      ∃ y, 2*a≤y ∧ P y ∧ y≠x ∧ HallMate a m (duo a c P x y) := by
    refine ⟨y,r,q,ne,f,?_⟩
    intro i g j t e
    obtain ⟨d,b,p',inj⟩ := k _ g j t.1.1 e
    obtain ⟨x1,y1⟩ := ok i ⟨g,j,t.1.1,e⟩ (fun h => t.2 (.inl h.symm))
    refine ⟨d,b,?_,fun z u' v' pz => inj z u' v' pz.1.1⟩
    rw [duo,cMove s r (by omega),cMove s v (by omega)]
    exact ⟨⟨p',x1⟩,y1⟩
  by_cases w : ∃ i, req i ∧ 2*a+f i=x
  · obtain ⟨i,t,eq⟩ := w
    have d := fire i t
    refine build (2*a+i) (by omega) t.2.2.1 (by omega) ?_
    intro j g ne
    obtain ⟨_,odd,_,inj⟩ := fire j g
    have ev := t.2.2.2
    exact ⟨fun e => ne (by have := inj i t.1 t.2.1 t.2.2.1 ev (by omega); omega),by omega⟩
  by_cases j : ∃ i, req i ∧ 2*a+i≠x
  · obtain ⟨i,t,ne⟩ := j
    refine build (2*a+i) (by omega) t.2.2.1 ne ?_
    intro j g _
    have odd := (fire j g).2.1; have ev := t.2.2.2
    exact ⟨fun z => w ⟨_,g,z⟩,by omega⟩
  obtain ⟨y,r,q,ne⟩ := opposite u v p
  refine ⟨y,r,q,ne,f,?_⟩
  intro i g t z e
  exact False.elim (j ⟨i,⟨g,t,z.1.1,e⟩,fun e => z.1.2 (.inl e.symm)⟩)

#print axioms partner

end
end NearPass.Hall
