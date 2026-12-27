import CrestPassMidDetour
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow.Shore
variable (s : Bounds a c k m) (h : Deck a c k m P)
include s h

def late (a k : Nat) (P : Board) := pop P (4*a+k+4) (5*a)
def Aperture (a k : Nat) (P : Board) := P (4*a+k+3) ∨ late a k P%2=1

theorem Deck.tip (d:ForkLaw a c k m) (v:Aperture a k P) :
    ¬goodAt a c off P (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have w:left a 2 P=1:=popSingle (by omega) (by omega) h.head (by intros;omega)
  have w':left a 3 P=1:=by
    refine popSingle (by omega) (by omega) h.head ?_
    intro z l u p;by_cases b:z=4*a+2
    · subst z;exact False.elim (h.miss p)
    omega
  have eq:tail a k 3 P=late a k P:=by
    unfold tail late;rw [grow _ (by omega),bit0 h.no,Nat.add_zero,show 4*a+k+3+1=4*a+k+4 by omega]
  by_cases r:late a k P%2=1
  · exact ((h.join s d (i:=3) (by omega) (by omega) (by omega) (by omega)).flip (by unfold D;omega)).reject
  have q:=v.resolve_right r
  have f:tail a k 2 P=1+late a k P:=by
    unfold tail late
    rw [grow _ (by omega),bit0 h.no,Nat.add_zero,
      Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),popSingle (by omega) (by omega) q (by intros;omega)]
  exact ((h.join s d (i:=2) (by omega) (by omega) (by omega) (by omega)).flip (by unfold D;omega)).reject

theorem Deck.origin : ¬goodAt a c off P (4*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases e:P (4*a+k+3)
  · have t:=h.free;unfold spare at t
    obtain ⟨z,l,u,p⟩:=popPoint (P:=P) (l:=4*a+m+1) (r:=4*a+k-2) (by omega)
    exact ((h.root s (by omega) (by omega) p (.inl ⟨e,by unfold D;omega⟩)).flip (by unfold D;omega)).reject
  by_cases b:pop P (4*a+k+3) (5*a)%2=0
  · have t:=h.free;unfold spare at t
    obtain ⟨z,l,u,p⟩:=popPoint (P:=P) (l:=4*a+m+1) (r:=4*a+k-2) (by omega)
    apply Answer.reject
    apply Answer.flip (x:=z) _ (by unfold D;omega)
    apply h.root s (by omega) (by omega) p
    right;rw [popEq (Q:=P) (by intro z l u;apply and_iff_left;unfold D;omega)];exact b
  obtain ⟨z,l,u,p⟩:=popPoint (P:=P) (l:=4*a+k+3) (r:=5*a) (by omega)
  have t:=popDrop (Q:=cut a c P z) l u p (by intro b l u;apply and_congr_right;intro _;unfold D;omega)
  exact ((h.root s (by omega) u p (.inr (by omega))).flip (by unfold D;omega)).reject

theorem Deck.mirror (l:4*a+3≤x) (u:x<5*a) (p:P x)
    (head:Head a m (cut a c P x)) : Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let Q:=cut a c P (4*a+1)
  have r: Q x:=⟨p,by unfold D;omega⟩
  refine ⟨p,⟨h.head,by unfold D;omega⟩,?_⟩
  rw [Interval.swapped]
  refine Narrow.Shore.Lower.mirror s ((h.oneBase s).shed s (by omega)) (shells s) ?_ ?_
  · intro z b v q first
    exact head _ b v ⟨q.1.1,q.2⟩ (fun t l u y=>first _ l u ⟨⟨y.1,by unfold D;omega⟩,y.2⟩)
  have t:=popDrop (Q:=cut a c Q x) (by omega:4*a+2≤x) (by omega : x<5*a+1) r
    (by intro z l u;change Q z ∧ ¬D _ _ _ _ ↔ _;apply and_congr_right;intro _;unfold D;omega)
  change pop (cut a c Q x) _ _%2=0;have v:=h.oneParity s;unfold Q at *;omega

omit h in
theorem Deck.flagOff (l:4*a+3≤x) (u:x<5*a) (p:P x) (ap:Aperture a k P)
    (v:¬Flag a k (cut a c P x)) :
    x≤4*a+k+3 ∧ late a k P%2=1 ∧ ¬cut a c P x (4*a+k+3) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have no:¬cut a c P x (4*a+k+3):=fun p=>v (.inl p)
  have e:pop (cut a c P x) (4*a+k+3) (5*a)%2≠0:=fun r=>v (.inr r)
  rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
    pop0 (by intro z l u q;rw [show z=4*a+k+3 by omega] at q;exact no q),Nat.zero_add] at e
  have r : x≤4*a+k+3 := by
    apply Nat.le_of_not_gt;intro r
    have g:=ap.resolve_left (fun t=>no ⟨t,by unfold D;omega⟩)
    have b:=popDrop (Q:=cut a c P x) (l:=4*a+k+4) (by omega) u p (by intro z l u;apply and_congr_right;intro _;unfold D;omega)
    unfold late at g;omega
  rw [popEq (Q:=P) (by intro z l u;apply and_iff_left;unfold D;omega)] at e
  exact ⟨r,by unfold late;omega,no⟩

#print axioms Deck.tip
#print axioms Deck.origin
#print axioms Deck.flagOff

end
end Screen.DuoPass.Middle
