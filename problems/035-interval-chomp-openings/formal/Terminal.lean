import Nibble

namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

def low (a c x : Nat) := c+1≤x ∧ x<a+4-2*c
def high (a c x : Nat) := 2*a+4-c≤x ∧ x<2*a
def middle (a x : Nat) := a-3≤x ∧ x<a+2

structure Base (a c : Nat) (P : Board) : Prop where
  zone : ∀ x, P x → x<a+4-2*c ∨ middle a x ∨ high a c x
  frontOK : front P = 3 ∨ front P = 5
  odd : N c P % 2 = 1

def level (q o : Nat) := (normal q ∧ o%2=0) ∨ (twoBit q ∧ o%2=1)

structure End (a c : Nat) (P : Board) : Prop extends Base a c P where
  side : back a P=23 → front P = 3
  mode : level (back a P) (O a c P)
  evenW : W a c P%2=0
  wall : W a c P≠0 → O a c P≠0

theorem Base.sz (s : Size a c) (b : Base a c P) : bounded P := by
  have := s.width; have := s.offset
  refine ⟨2*a,fun x p => ?_⟩
  have t := b.zone x p
  unfold middle high at t
  omega

theorem Base.emptyZ (s : Size a c) (b : Base a c P) : Z a c P = 0 := by
  have := s.width; have := s.offset
  apply pop0
  intro x h g p
  have t := b.zone x p
  unfold middle high at t
  omega

theorem Base.after (s : Size a c) (b : Base a c P) (hx : c+1≤x) :
    Base a c (cut a c P x) := by
  have := s.offset
  refine ⟨fun y p => b.zone y p.1,?_,?_⟩
  · rw [frontEq s (by omega)]
    exact b.frontOK
  · rw [show N c (cut a c P x) = N c P from cPop (by omega) (by omega)]
    exact b.odd

theorem clearHigh (s : Size a c) (u : c≤x) (v : x<a+4-2*c) :
    W a c (cut a c P x) = 0 := by
  have := s.width; have := s.offset
  apply pop0
  intro y l r p
  apply p.2
  unfold D
  omega

theorem goO (s : Size a c) (b : Base a c P) (xO : low a c x) (p : P x) :
    Base a c (cut a c P x) ∧ front (cut a c P x) = front P ∧
    back a (cut a c P x) = back a P ∧ W a c (cut a c P x)=0 ∧
    O a c (cut a c P x)+1=O a c P := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := xO
  exact ⟨b.after s l,frontEq s (by omega),backEq s (by omega) (by omega),
    clearHigh s (by omega) r,dPop (by omega) l r p⟩

theorem stayO (s : Size a c) (h : a-3≤x) : O a c (cut a c P x) = O a c P := by
  have := s.width; have := s.offset
  exact cPop (by omega) (by omega)

theorem useO (s : Size a c) (b : Base a c P) (side : back a P=23 → front P=3)
    (mode : level (back a P) (O a c P+1)) (ne : O a c P≠0) :
    Return a c (End a c) P := by
  obtain ⟨x,l,r,p⟩ := popPoint ne
  obtain ⟨u,f,q,w,k⟩ := goO s b ⟨l,r⟩ p
  refine .inr ⟨x,p,.inl ⟨u,?_,?_,by rw [w],fun h => False.elim (h w)⟩⟩
  · rwa [q,f]
  rw [q]; rcases mode with ⟨m,v⟩|⟨m,v⟩
  · exact .inl ⟨m,by omega⟩
  · exact .inr ⟨m,by omega⟩

theorem popVoid {l r : Nat} (w : pop P l r=0) {y : Nat} (u : l≤y) (v : y<r) : ¬P y := by
  intro h
  have d := monoPop (l:=l) P (show y+1≤r by omega)
  rw [pop,ite_eq_left u,bit1 h] at d
  omega

theorem voidCut {l r : Nat} (w : pop P l r=0) :
    pop (cut a c P x) l r=0 := pop0 fun _ u v p => popVoid w u v p.1

theorem useQ (s : Size a c) (b : Base a c P) (t : twoBit (back a P))
    (ow : O a c P%2=0) (w : W a c P=0) : Return a c (End a c) P := by
  have := s.width; have := s.offset
  obtain ⟨j,h,ok,new⟩ := nextStep _ t
  have p := (hasQ s _ (by omega)).mpr ok
  have e := eraseOne s j (by omega) p
  have u : W a c (cut a c P (a-3+j))=0 := voidCut w
  refine .inr ⟨_, p, .inl ⟨b.after s (by omega), ?_, ?_, by rw [u],fun h => False.elim (h u)⟩⟩
  · unfold smallBit at new
    omega
  · rw [e,stayO s (by omega)]
    exact .inl ⟨.inl new,ow⟩

theorem termQ (s : Size a c) (t : End a c P) (m : middle a x) (p : P x) :
    Return a c (End a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := m
  by_cases h : Five.small (front (cut a c P x)) (back a (cut a c P x))
  · have mode := t.mode
    have b := t.toBase.after s (x:=x) (by omega)
    have o := stayO (P:=P) s l
    have splitq : normal (back a P) ∨ twoBit (back a P) := mode.imp And.left And.left
    rcases keyCheck s t.frontOK l r p splitq h with ⟨u,v⟩|⟨u,v⟩
    · have eo : O a c P%2=0 := by
        unfold level twoBit at mode; omega
      by_cases empty : W a c P=0
      · have d : W a c (cut a c P x)=0 := voidCut empty
        exact useQ s b v (o.symm ▸ eo) d
      · have ve : back a (cut a c P x)≠23 := by unfold twoBit at v; omega
        exact useO s b (fun e => False.elim (ve e)) (.inr ⟨v,by omega⟩) (by rw [o]; exact t.wall empty)
    · have eo : O a c P%2=1 := by
        unfold level normal smallBit at mode
        unfold twoBit at u; omega
      have ve : back a (cut a c P x)≠23 := by unfold smallBit at v; omega
      exact useO s b (fun e => False.elim (ve e)) (.inl ⟨.inl v,by omega⟩) (by omega)
  exact .inl (.inl h)

end
end Rim
