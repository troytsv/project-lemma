import EdgeFinishGap
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Hub (a c : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  all : AllLow a c P
  topB : P (a+c+1)
  side : edge a P=1
  lim : ∀ x, P x → plain a c x ∨ (a+c+1≤x ∧ x≤2*a)

def notch (a c : Nat) (P : Board) :=
  ∀ x, a+3≤x → x<a+c+1 → (P x ↔ x≠a+c-1)

theorem notchZ (s : Size a c) (u : notch a c P) :
    Z a c P = c-3+toe a P := by
  have := s.width; have := s.offset
  have d : pop P (a+3) (a+c+1)+1=pop (fun _ => True) (a+3) (a+c+1) := by
    apply popDrop (x:=a+c-1) (by omega) (by omega) trivial
    intro z l r; rw [u z l r,true_and]
  rw [popfull (P:=fun _ => True) (by intros; trivial)] at d
  have m : pop P (a+2) (a+3) = toe a P := by
    rw [pop,ite_eq_left (by omega),pop0 (by intro z l r; omega),Nat.zero_add]
    rfl
  unfold Z; rw [popAdd _ (show a+2≤a+3 by omega) (show a+3≤a+c+1 by omega),m]; omega

theorem Hub.no (s : Size a c) (u : Hub a c P) : N c P%2=0 ∧ O a c P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have := fullNO s u.all; omega

theorem Hub.replyLow (s : Size a c) (u : Hub a c P) (t : toe a P=1)
    (l : 3≤x) (r : x<a+4-2*c) (p : P x) (h : ¬mark a c (cut a c P x)) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨n,o⟩ := u.no s
  by_cases k : x≤c
  · have p0 := u.all (c+2) (by omega)
    apply solved p0 (by unfold D; omega)
    apply anchorFour s u.toFloor n o u.side t l k ⟨by omega,by omega⟩ p p0
      (mustZ s u.toFloor n l k p h)
    intro i pi
    have m := u.lim i pi.1.1; unfold plain at m ⊢; unfold duo cut D at pi; omega
  have a0 := u.all 3 (by omega)
  apply solved a0 (by unfold D; omega)
  rw [swapped]
  apply anchorFour s u.toFloor n o u.side t (by omega) (by omega)
    ⟨by omega,by omega⟩ a0 p (by rw [truncZ s (onToe t)])
  intro i pi
  have m := u.lim i pi.1.1; unfold plain at m ⊢; unfold duo cut D at pi; omega

theorem Hub.highPair (s : Size a c) (u : Hub a c P) (hx : a+2≤x) (hy : a+2≤y)
    (d : x≠y) (p : P x) (q : P y) :
    Shut a c (duo a c P x y) ∧ Floor a c (duo a c P x y) ∧
    AllLow a c (duo a c P x y) ∧ edge a (duo a c P x y)=1 ∧
    (∀ i, i≤2*a → (duo a c P x y i ↔ P i ∧ x≠i ∧ y≠i)) ∧ ¬D a c x y := by
  have := s.width; have := s.offset
  have m := u.lim _ p; have k := u.lim _ q; unfold plain at m k
  refine ⟨(u.shut.after s x).after s y,floorD s u.toFloor (by omega) (by omega) (by omega)
    (by omega),fun i l => (duo_eq ..).mpr ⟨u.all _ l,by unfold Gone D; omega⟩,?_,?_,by unfold D; omega⟩
  · unfold duo
    rw [sameEdge s (by omega) (by unfold rim; omega),
      sameEdge s (by omega) (by unfold rim; omega),u.side]
  intro i l
  rw [duo_eq]
  apply and_congr_right; intro _
  unfold Gone D; omega

theorem Hub.hitTop (s : Size a c) (e : BaseSupport a c) (u : Hub a c P)
    (hi : ∀ i, P i → i<2*a) (z : Z a c P%2=1) (v : pop P (a+c+2) (2*a)%2=1)
    (l : a+c+2≤x) (p : P x) :
    Good a c (duo a c P x (a+c+1)) := by
  have := s.width; have := s.offset
  have hx := hi x p
  obtain ⟨b,f,g,k,_,d⟩ := u.highPair s (by omega) (by omega) (by omega) p u.topB
  have zz := cntZ (by omega) (by omega) p u.topB d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at zz
  have tt := (sameHeads (P:=P) (x:=x) (y:=a+c+1) s (by omega) (by omega) (by omega) (by omega)).2
  have r : Below a c (2*a) (duo a c P x (a+c+1)) := by
    intro i pi
    have h := hi _ pi.1.1; have m := u.lim _ pi.1.1
    unfold plain at m ⊢; unfold duo cut D at pi; omega
  have mm := cnt (l:=a+c+2) (r:=2*a) (by omega) (by omega) p u.topB d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at mm
  rcases bit01 P (a+2) with t|t <;> change toe a P=_ at t
  · exact e.three b f g r k (by omega) (by omega) (by omega)
  apply e.two b f g _ k (by omega) (by omega)
  · rw [popAdd _ (show a+c+2≤2*a by omega) (show 2*a≤2*a+2 by omega),
      pop0 (l:=2*a) (by intro i l' _ g; have := hi _ g.1.1; omega)]
    omega
  intro i pi; have m := r i pi; unfold plain at m ⊢; omega

theorem Hub.replyHigh (s : Size a c) (e : BaseSupport a c) (u : Hub a c P)
    (hi : ∀ i, P i → i<2*a) (z : Z a c P%2=1) (v : pop P (a+c+2) (2*a)%2=1)
    (l : a+c+1≤x) (p : P x) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases k : x=a+c+1
  · subst x
    obtain ⟨i,m,n,q⟩ := popPoint (show pop P (a+c+2) (2*a)≠0 by omega)
    apply solved q (by unfold D; omega)
    rw [swapped]
    exact u.hitTop s e hi z v m q
  exact solved u.topB (by unfold D; omega) (u.hitTop s e hi z v (by omega) p)

theorem extraNormal (s : Size a c) (f : Floor a c P) (k : edge a P=1)
    (t : toe a P=0) : normal (back a P) := by
  rw [f.mask s,t]; unfold edge at k; unfold normal; omega

theorem Hub.dropZ (s : Size a c) (e : BaseSupport a c) (u : Hub a c P)
    (z : Z a c P%2=1) (hx : zed a c x) (p : P x)
    (no : x=a+2 ∨ toe a P=0) :
    Good a c (duo a c P x (c+1)) := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := hx
  obtain ⟨n,o⟩ := u.no s
  have q := u.all (c+1) (by omega)
  have d : ¬D a c x (c+1) := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at oo
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at zz
  have f := floorD (x:=x) (y:=c+1) s u.toFloor (by omega) (by omega) (by omega) (by omega)
  apply e.seven (P:=duo a c P x (c+1)) ((u.shut.after s x).after s _) _
    ((front7 _).mpr f.three) _ (by omega) (by omega) (by omega)
  rotate_left
  · apply extraNormal s f
    · unfold duo
      rw [sameEdge s (by omega) (by unfold rim; omega),
        sameEdge s (by omega) (by unfold rim; omega),u.side]
    unfold duo
    rw [sameToe s (by omega) (by omega)]
    by_cases j : x=a+2
    · subst x; exact goneToe s
    rw [sameToe s (by omega) (by omega)]; exact no.resolve_left j
  intro i pi
  have h := u.lim _ pi.1.1
  unfold plain at h ⊢; unfold duo cut D at pi; omega

end
end Rim.EdgeFinish
