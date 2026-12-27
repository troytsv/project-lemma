import EdgeFinishU
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


def HP (a c : Nat) := Adj (2*a+3) (2*a+c-1)

structure LR (a c : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  zone : ∀ i, P i → plain a c i ∨ (2*a+3≤i ∧ i<2*a+c-1)
  neg : P a ∧ P (a+1) ∧ P (a+2)
  n : N c P%2=0
  o : O a c P%2=0
  z : Z a c P%2=0
  paired : Kept P (HP a c)

theorem lastOther {b : Nat} (good : ∃ i, i<b ∧ P i) :
    ∃ i, i<b ∧ P i ∧ ∀ z, z<b → P z → z≤i := by
  induction b with
  | zero => obtain ⟨_,k,_⟩ := good; omega
  | succ b ih =>
    by_cases h : P b
    · exact ⟨_,by omega,h,by intro z m _; omega⟩
    have m : ∀ z, z<b+1 → P z → z<b := by
      intro z l p; have ne : z≠b := fun e => h (e ▸ p); omega
    obtain ⟨z,l,p⟩ := good
    obtain ⟨i,l',p',v⟩ := ih ⟨z,m _ l p,p⟩
    exact ⟨i,by omega,p',fun j k q => v j (m j k q) q⟩

theorem lastH (s : Size a c) (sh : Shut a c P) (v : Kept P (HP a c))
    (l : low a c x) (r : low a c y) (mx : ∀ i, low a c i → P i → i≤x ∨ i≤y) :
    Kept (duo a c P x y) (HP a c) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  unfold low at l r
  intro i j b
  rw [duo_eq,duo_eq,v i j b]
  apply and_congr_right; intro h
  unfold HP Adj at b
  have del : ∀ t, 2*a+3≤t → t<2*a+c-1 → (Gone a c x y t ↔
    (t+c≤x+2*a ∨ t+c≤y+2*a)) := by
    intro t u v
    unfold Gone D; omega
  rw [del i (by omega) (by omega),del j (by omega) (by omega)]
  have k : j+c≠x+2*a+1 ∧ j+c≠y+2*a+1 ∨ j≤x+2*a-c ∨ j≤y+2*a-c := by
    by_cases l' : j≤x+2*a-c ∨ j≤y+2*a-c
    · exact .inr l'
    left
    by_cases eq : j+c=x+2*a+1 ∨ j+c=y+2*a+1
    · have t : j+c-2*a<a+4-2*c := by omega
      have p := sh (j+c-2*a) j (.inl t) h (by unfold D; omega)
      have := mx _ ⟨by omega,t⟩ p
      omega
    omega
  omega

theorem LR.step (s : Size a c) (u : LR a c P) (l : low a c x ∨ 2*a+3≤x)
    (r : low a c y ∨ 2*a+3≤y) (p : P x) (q : P y) (d : ¬D a c x y)
    (oo : O a c (duo a c P x y)%2=0) (k : Kept (duo a c P x y) (HP a c)) :
    LR a c (duo a c P x y) := by
  have := s.width; have := s.offset
  unfold low at l r
  have nn := cntN s p q d; have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn zz
  have := u.n; have := u.z
  refine ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),
    (u.shut.after s _).after s _,fun _ pi => u.zone _ pi.1.1,
    ⟨(duo_eq ..).mpr ⟨u.neg.1,?_⟩,(duo_eq ..).mpr ⟨u.neg.2.1,?_⟩,
    (duo_eq ..).mpr ⟨u.neg.2.2,?_⟩⟩,by omega,oo,by omega,k⟩
  all_goals unfold Gone D; omega

theorem LR.pairL (s : Size a c) (u : LR a c P) (l : low a c x) (p : P x) :
    Return a c (LR a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨i,v,w,k,m⟩ := popOther l.1 l.2 p u.o
  obtain ⟨y,h,⟨g,q,n⟩,mx⟩ := lastOther (b:=a+4-2*c) (P:=fun y => c+1≤y ∧ P y ∧ y≠x)
    ⟨i,w,v,k,m⟩
  have r : low a c y := ⟨g,h⟩
  have d : ¬D a c x y := by unfold low at l; unfold D; omega
  apply reply q d
  apply u.step s (.inl l) (.inl r) p q d
  · have oo := cntO s p q d; have := u.o
    unfold low at l r
    rw [ite_eq_left l,ite_eq_left r] at oo
    omega
  apply lastH s u.shut u.paired l r
  intro z b v
  by_cases j : z=x
  · omega
  exact .inr (mx z b.2 ⟨b.1,v,j⟩)

theorem LR.pairH (s : Size a c) (u : LR a c P)
    (e : On (HP a c) x) (p : P x) : Return a c (LR a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨i,j,h,k⟩ := e
  have l := u.paired i j h
  have v : P i ∧ P j := by
    rcases k with rfl|rfl
    · exact ⟨p,l.mp p⟩
    exact ⟨l.mpr p,p⟩
  unfold HP Adj at h
  have d : ¬D a c i j := by unfold D; omega
  have oo := cntO s v.1 v.2 d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at oo
  have := u.o
  have r : LR a c (duo a c P i j) := by
    apply u.step s (.inr (by omega)) (.inr (by omega)) v.1 v.2 d (by omega)
    intro z w t
    rw [duo_eq,duo_eq,u.paired z w t]
    apply and_congr_right; intro _
    unfold HP Adj at t; unfold Gone D; omega
  rcases k with rfl|rfl
  · exact reply v.2 d r
  apply reply v.1 (by unfold D; omega)
  rw [swapped]; exact r

#print axioms LR.pairL

end
end Rim.EdgeFinish
