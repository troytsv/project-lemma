import Terminal

namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

theorem termO (s : Size a c) (t : End a c P) (u : low a c x) (p : P x) :
    Return a c (End a c) (cut a c P x) := by
  obtain ⟨b,f,q,w,o⟩ := goO s t.toBase u p
  rcases t.mode with ⟨h,e⟩|⟨h,e⟩
  · apply useO s b
    · rw [f,q]; exact t.side
    · rw [q,o]; exact .inl ⟨h,e⟩
    · omega
  exact useQ s b (q.symm ▸ h) (by omega) w

theorem goW (s : Size a c) (b : Base a c P) (h : high a c x) (p : P x) :
    Base a c (cut a c P x) ∧ front (cut a c P x) = front P ∧
    back a (cut a c P x) = back a P ∧ O a c (cut a c P x)=O a c P ∧
    W a c (cut a c P x)+1=W a c P := by
  have := s.width; have := s.offset
  obtain ⟨l,r⟩ := h
  exact ⟨b.after s (by omega), frontEq s (by omega),backEq s (by omega) (by omega),
    stayO s (by omega),dPop (by omega) l r p⟩

theorem termW (s : Size a c) (t : End a c P) (h : high a c x) (p : P x) :
    Return a c (End a c) (cut a c P x) := by
  have := s.width; have := s.offset
  have e := t.evenW
  obtain ⟨l,r⟩ := h
  obtain ⟨y,u,v,d,ne⟩ := popOther l r p e
  have m : ¬D a c x y := by unfold D; omega
  obtain ⟨b,f,q,o,w⟩ := goW s t.toBase ⟨l,r⟩ p
  obtain ⟨b',f',q',o',w'⟩ := goW s b ⟨u,v⟩ ⟨d,m⟩
  apply reply d m
  unfold duo
  refine ⟨b',?_,?_,by omega,?_⟩
  · rw [f',f,q',q]; exact t.side
  · rw [q',q,o',o]; exact t.mode
  · rw [o',o]; exact fun _ => t.wall (by omega)

theorem nStep (s : Size a c) (l : 3≤x) (r : x<c+1) (p : P x) :
    N c (cut a c P x)+1 = N c P := by
  have := s.width
  exact dPop (by omega) l r p

theorem sameFlag (s : Size a c) (l : 2<x) (P : Board) :
    bit (cut a c P x) 0 + bit (cut a c P x) 1 + bit (cut a c P x) 2 =
    bit P 0 + bit P 1 + bit P 2 := by
  have := s.width
  rw [bits (by omega),bits (by omega),bits (by omega)]
  repeat' first | split | omega

theorem terminal (s : Size a c) (t : End a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (t.toBase.sz s) t
  intro Q u
  have f := terminalFlag u.frontOK
  have o := u.odd
  constructor
  · rintro (w|⟨w,_⟩)
    · exact w (terminalQuiet u.frontOK (u.mode.imp And.left And.left) u.side)
    omega
  intro x p
  rcases u.zone _ p with r|m|h
  · by_cases le : x≤2
    · exact lowTip s le p (by omega)
    by_cases lt : x<c+1
    · left; right
      refine ⟨?_,by rw [show Z a c (cut a c Q x)=0 from voidCut (u.toBase.emptyZ s)]⟩
      rw [sameFlag s (by omega)]
      have step := nStep s (by omega) lt p
      omega
    exact termO s u ⟨by omega,r⟩ p
  · exact termQ s u m p
  exact termW s u h p

#print axioms terminal
end
end Rim
