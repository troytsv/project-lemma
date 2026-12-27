import EightHeadRiverCheck
namespace Interval.Eight.River
open Quiet Rear
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K g q : Nat} {P Q:Board} {B:Data} {J:Mark}

open Jet

def strip (a y:Nat) (P:Board) : Board :=
  fun i=>if i<y then P (a+i) else P (2*a+(i-7))
def word (a y:Nat) (P:Board) := digits (strip a y P) 0 12

theorem joinDigits (P:Board) (x y z:Nat) :
    digits P x (y+z)=digits P x y + 2^y*digits P (x+y) z := by
  induction z with
  | zero => simp [digits]
  | succ z ih =>
    rw [←Nat.add_assoc, digits, ih, digits, Nat.pow_add, Nat.mul_add,
        Nat.add_assoc (digits _ _ _), Nat.add_assoc x, Nat.mul_left_comm]

theorem sameDigits (e:∀ i,i<n → (P (x+i) ↔ Q (y+i))) : digits P x n=digits Q y n := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [digits,digits,ih (fun i h=>e i (by omega))]
    by_cases b:P (x+n)
    · rw [bit1 b,bit1 ((e n (by omega)).mp b)]
    rw [bit0 b,bit0 (mt (e n (by omega)).mpr b)]

theorem readWord (P:Board) (l:7≤y) (u:y≤11) :
    word a y P=digits P a y+2^y*digits P (2*a+(y-7)) (12-y) := by
  unfold word
  conv => lhs;arg 3;rw [show 12=y+(12-y) by omega]
  rw [joinDigits,Nat.zero_add]
  congr 1
  · apply sameDigits
    intro j h;rw [Nat.zero_add,strip,ite_eq_left (by omega)]
  apply congrArg (2^y*·)
  apply sameDigits
  intro j _
  rw [strip,ite_eq_right (by omega),show 2*a+(y+j-7)=2*a+(y-7)+j by omega]

theorem last (v:∃r,y-7≤r ∧ r<n ∧ P (2*a+r)) :
    ∃ r,y-7≤r ∧ r<n ∧ P (2*a+r) ∧ ∀j,r<j→j<n→¬P (2*a+j) := by
  induction n with
  | zero=>obtain ⟨_,_,h,_⟩:=v;omega
  | succ n ih =>
    by_cases b:P (2*a+n)
    · obtain ⟨r,l,u,_⟩:=v
      exact ⟨n,by omega,by omega,b,by intros;omega⟩
    obtain ⟨r,l,u,w⟩:=v
    have z:r<n:=by by_cases e:r=n;subst r;contradiction;omega
    obtain ⟨t,g,h,p,m⟩:=ih ⟨_,l,z,w⟩
    refine ⟨t,g,by omega,p,?_⟩
    intro j lj uj
    by_cases e:j=n
    · subst j;exact b
    exact m j lj (by omega)

theorem compress (lo:31≤a) (f:Front a 8 allPts 0 P) (l:7≤y)
    (v:∃j,y-7≤j ∧ j<5 ∧ P (2*a+j)) :
    ∃ r,y-7≤r ∧ r<5 ∧ ∃ h,h<64 ∧ word a y P=group r h := by
  obtain ⟨r,g,h,p,z⟩:=last v
  let W:=strip a y P
  have bottom:digits W 0 (r+1)=2^(r+1)-1 := by
    apply digFull
    intro j hj
    rw [Nat.zero_add,show W=strip a y P by rfl,strip,ite_eq_left (by omega)]
    exact f.2.2 _ p _ trivial (by unfold D;omega)
  have top:W (0+(r+7)):=by
    change strip _ _ _ _;rw [Nat.zero_add,strip,ite_eq_right (by omega),
      show r+7-7=r by omega];exact p
  have roof:∀ n,r+8≤n→n≤12→digits W 0 n=digits W 0 (r+7+1) := by
    intro n e t
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases b:n=r+7
      · subst n;rfl
      have gone:¬W (0+n):=by
        change ¬strip _ _ _ _;rw [Nat.zero_add,strip,ite_eq_right (by omega)]
        exact z _ (by omega) (by omega)
      rw [digits,bit0 gone,Nat.zero_mul,Nat.add_zero,ih (by omega) (by omega)]
  refine ⟨r,g,h,digits W (0+(r+1)) 6,width _ _ _,?_⟩
  change digits W 0 12=_
  rw [roof 12 (by omega) (by omega),digits,bit1 top,Nat.one_mul,
    show r+7=r+1+6 by omega,joinDigits,bottom,group,Nat.shiftLeft_eq,Nat.add_mul,
    Nat.one_mul,Nat.mul_comm (digits _ _ _)]
  rw [show r+1+6=r+7 by omega]
  have t := Nat.two_pow_pos (r+7)
  have := Nat.two_pow_pos (r+1)
  omega

#print axioms compress
end
end Interval.Eight.River

