import LastCutEnter
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem Opening.answer (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) (o : Opening m r p y) (sel : x=p ∨ x=y) :
    ∃ i,goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have :=e.eq; have :=e.small; have :=o.gap;have :=o.bridge
  have d:=Pair.freeEdge e o.range o.live
  have g:=Pair.play e pt rt (o.enter e h)
  rcases sel with rfl|rfl
  · exact ⟨_,⟨filled e h (by omega) (by omega),by unfold D;omega⟩,g⟩
  rw [swapped] at g
  exact ⟨_,⟨filled e h (by omega) (by omega),by unfold D;omega⟩,g⟩

theorem front (e : Edge a c m) (h : Initial a c m P) : Frame a c m P :=
  ⟨current h,fun z v=>h.2.1 _ (by have := e.small;omega)⟩

theorem protect (e : Edge a c m) (h : Initial a c m P) :
    ∀ z,7*m+1≤z → z<9*m-4 → P z :=
  fun z l u=>filled e h (by have :=e.eq;omega) (by omega)

theorem parities (e : Edge a c m) (h : Initial a c m P) (k : r<4) :
    pop P a (6*m-2+r)%2=r%2 ∧ pop P (9*m-2+r) (10*m-2+r)%2=1 := by
  have :=e.eq;have :=e.small;have :=e.odd
  rw [popfull (l:=a) (fun z l u=>filled e h l (by omega)),
    popfull (l:=9*m-2+r) (fun z l u=>filled e h (by omega) (by omega))]
  omega

theorem coverage (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) (l : a≤x) (u : x<10*m+1) :
    ∃ i,goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have :=e.eq; have :=e.small; have :=e.odd
  have px:=filled e h l (by omega)
  have f:=front e h
  by_cases d : 9*m-1≤x
  · obtain ⟨r,hr,b,v,w⟩ : ∃ r,r<4 ∧ r%2=1 ∧ 9*m-2+r≤x ∧ x<10*m-2+r := by
      by_cases g : x<10*m-1
      · exact ⟨1,by omega,by omega,by omega,by omega⟩
      exact ⟨3,by omega,by omega,by omega,by omega⟩
    obtain ⟨s,t⟩:=parities e h hr
    exact f.high e rt hr v w px (s.trans b) t
  by_cases k : 9*m-4≤x
  · exact Opening.answer (p:=6*m) (y:=x) (r:=1) e pt rt h
      ⟨by omega,by omega,by omega,by unfold loose;omega,by omega⟩ (.inr rfl)
  by_cases b : 7*m+1≤x
  · exact f.hit e pt (protect e h) b (by omega)
  by_cases j : 6*m<x
  · exact Opening.answer (p:=5*m+1) (y:=x) (r:=0) e pt rt h
      ⟨by omega,by omega,by omega,by unfold loose;omega,by omega⟩ (.inr rfl)
  by_cases v : x≤5*m ∨ x%2=1
  · exact f.drive e rt (r:=2) (t:=x+a) (by omega) l (by omega) px
      (parities e h (r:=2) (by omega)).1 (by omega)
      (fun z s t=>⟨fun _=>t,fun _=>filled e h (by omega) (by omega)⟩) (by omega)
  obtain ⟨r,o⟩ : ∃ r,Opening m r x (7*m) := by
    by_cases g : x=6*m
    · exact ⟨1,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
    by_cases d' : x=6*m-2
    · exact ⟨2,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
    exact ⟨0,by omega,by omega,by omega,by unfold loose;omega,by omega⟩
  exact o.answer e pt rt h (.inl rfl)

theorem localCut (e : Edge a c m) (pt : PTest a c m) (rt : RLaw a c m)
    (h : Initial a c m P) : ¬wake a (2*m) m P ∧
      ∀ x,x<10*m+1 → ¬goodAt a c (wake a (2*m) m) P x := by
  have f:=front e h
  refine ⟨full f.low (f.pin e),?_⟩
  intro x u
  by_cases b : x<a
  · exact f.early e pt rt (protect e h) (fun _ k _=>(parities e h k).2) b
  exact fun g=>(recursion.mp g.2).2 (coverage e pt rt h (by omega) u)

#print axioms localCut

end LastCut
end
end EvenG.LastFront
