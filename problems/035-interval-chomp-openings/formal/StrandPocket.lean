import StrandSide
import StrandSmall
import StrandHingeStep

namespace Interval.Strand
noncomputable section
set_option maxHeartbeats 1400000
variable {a c x y z : Nat} {P : Board}

def must (a c z : Nat) := z≤2 ∨ z=c-1 ∨ z=c ∨ z=a-1 ∨ z=a ∨ z=a+2 ∨ z=2*a-1

structure Pocket (a c : Nat) (P : Board) : Prop where
  pins : ∀ z, must a c z → P z
  loc : ∀ z, P z → must a c z ∨ (3≤z ∧ z<c-2) ∨ (a+3≤z ∧ z<a+c-2)
  link : P 3 ∨ ∀ z, a+3≤z → z<a+c-2 → P z → False
  odd : pop P 3 (c-2)%2=1
  even : pop P (a+3) (a+c-2)%2=0

theorem Pocket.shape (_s : Size a c) (g : Pocket a c P) (z : Nat) :
    P z ↔ must a c z ∨ (3≤z ∧ z<c-2 ∧ P z) ∨ (a+3≤z ∧ z<a+c-2 ∧ P z) := by
  constructor
  · intro q;exact (g.loc z q).imp_right fun h => h.imp (fun ⟨l,r⟩ => ⟨l,r,q⟩) (fun ⟨l,r⟩ => ⟨l,r,q⟩)
  rintro (e|⟨_,_,e⟩|⟨_,_,e⟩)
  · exact g.pins _ e
  · exact e
  exact e

theorem Pocket.lowReturn (s : Size a c) (g : Pocket a c P)
    (h : 1≤x ∧ x≤2) (r : c-1≤y ∧ y≤c) :
    Hinged a c (3-x) (duo a c P x y) := by
  have := s.line;have := s.bound
  have f (z : Nat) : duo a c P x y z ↔
      z=0 ∨ z=3-x ∨ (3≤z ∧ z<c-2 ∧ P z) ∨ (c-1≤z ∧ z≤c ∧ z≠y) ∨ z=a-1 ∨ z=a := by
    rw [duo_eq];have b:=g.shape s z;unfold must at b;unfold Gone D;by_cases e : P z <;> simp [e] at b ⊢ <;> omega
  refine ⟨by omega,fun p => by rw [f] at p;omega, fun z q => by rw [f] at q;omega,
    by simp only [f];grind,by rw [f,f];grind,
    .inr (fun z u p => by rw [f] at p;omega),?_,by rw [pop0 (by intro z l t;rw [f];omega)]⟩
  rw [Rim.popAdd _ (show 3≤c-2 by omega) (by omega)]
  rw [popEq (Q:=P) (by intro z l t;rw [f];grind)]
  have h : ∃ t, c-2≤t ∧ t<c+1 ∧ duo a c P x y t ∧
      (∀ z, c-2≤z → z<c+1 → duo a c P x y z → z=t) := by
    refine ⟨2*c-1-y,by omega,by omega,by rw [f];omega,?_⟩
    intro z l k e;rw [f] at e;omega
  obtain ⟨t,l,k,q,d⟩ := h
  rw [popSingle l k q d]
  have := g.odd;omega

theorem Pocket.sideReturn (s : Size a c) (g : Pocket a c P) :
    Side a c (duo a c P a (2*a-1)) := by
  have := s.line;have := s.bound
  have f (z : Nat) : duo a c P a (2*a-1) z ↔
      z≤2 ∨ (3≤z ∧ z<c-2 ∧ P z) ∨ z=c-1 ∨ z=c ∨ z=a-1 ∨ z=a+2 ∨
       (a+3≤z ∧ z<a+c-2 ∧ P z) := by
    rw [duo_eq];have b:=g.shape s z;unfold must at b;unfold Gone D;by_cases e : P z <;> simp [e] at b ⊢ <;> omega
  refine ⟨fun z q => by rw [f] at q;grind,by simp only [f];grind,?_,?_,?_⟩
  · rcases g.link with p|b
    · left;rw [f];grind
    right;intro z l q;rw [f] at q;exact b z l (by omega) (by grind)
  · have d (z : Nat) : ground a (duo a c P a (2*a-1)) z ↔
        z≤2 ∨ (3≤z ∧ z<c-2 ∧ P z) ∨ z=c-1 ∨ z=c ∨ z=a+2 ∨
        (a+3≤z ∧ z<a+c-2 ∧ P z) := by unfold ground;rw [f];grind
    rw [Rim.popAdd _ (show 3≤c-2 by omega) (by omega),popEq (Q:=P)
      (by intro z l r;rw [d];grind),Rim.popAdd _ (show c-2≤c-1 by omega) (by omega),
      pop0 (l:=c-2) (by intro z l r;rw [d];omega),Rim.popAdd _ (show c-1≤c+1 by omega) (by omega),
      popfull (l:=c-1) (by intro z l r;rw [d];omega),
      popSingle (x:=a+2) (l:=c+1) (by omega) (by omega) (by rw [d];omega)
        (by intro z l r k;rw [d] at k;omega)]
    have :=g.odd;omega
  rw [Rim.popAdd _ (show a+3≤a+c-2 by omega) (by omega),popEq (Q:=P)
    (by intro z l r;rw [f];grind),pop0 (l:=a+c-2) (by intro z l r;rw [f];grind),Nat.add_zero]
  exact g.even

theorem Pocket.bareReturn (s : Size a c) (g : Pocket a c P)
    (l : a+2≤x) (r : x<a+c-2) (px : P x) :
    Bare a c (duo a c P (a-1) x) := by
  have := s.line;have := s.bound
  have f (z : Nat) : duo a c P (a-1) x z ↔
      z≤2 ∨ (3≤z ∧ z<c-2 ∧ P z) ∨ z=c-1 ∨ z=c ∨ z=a ∨
        (a+2≤z ∧ z<a+c-2 ∧ P z ∧ z≠x) := by
    rw [duo_eq];have b:=g.shape s z;unfold must at b;unfold Gone D;by_cases e : P z <;> simp [e] at b ⊢ <;> omega
  refine ⟨fun z q => by rw [f] at q;omega,by rw [f];omega,by rw [f];omega,
    by simp only [f];omega,?_,?_⟩
  · rw [Rim.popAdd _ (show 0≤3 by omega) (by omega),popfull (by intro z l r;rw [f];omega),
      Rim.popAdd _ (show 3≤c-2 by omega) (by omega),popEq (Q:=P) (by intro z l r;rw [f];grind),
      Rim.popAdd _ (show c-2≤c-1 by omega) (by omega),pop0 (l:=c-2) (by intro z l r;rw [f];omega),
      popfull (l:=c-1) (by intro z l r;rw [f];omega)]
    have := g.odd;omega
  have b : pop P (a+1) (a+c)%2=1 := by
    rw [Rim.popAdd _ (show a+1≤a+3 by omega) (by omega),
      popSingle (x:=a+2) (by omega) (by omega) (g.pins _ (by unfold must;omega))
        (by intro z u v p;have :=g.loc _ p;unfold must at this;omega),
      Rim.popAdd _ (show a+3≤a+c-2 by omega) (by omega),
      pop0 (l:=a+c-2) (by intro z u v p;have :=g.loc _ p;unfold must at this;omega)]
    have :=g.even;omega
  have t : pop (duo a c P (a-1) x) (a+1) (a+c)+1=pop P (a+1) (a+c) := by
    apply popDrop (by omega) (by omega) px
    intro z u v;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  omega
#print axioms Pocket.lowReturn
#print axioms Pocket.bareReturn
#print axioms Pocket.sideReturn
end
end Interval.Strand
