import EdgePassOne
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

structure Base (a c : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  zone : ∀ x, P x → plain a c x ∨ Jay a c x
  n : N c P%2=0
  o : O a c P%2=0
  j : jCount a c P%2=0
  h : edge a P=1 ∨ edge a P=2
  z : Z a c P%2=edge a P%2

theorem baseA (s : Size a c) (u : Base a c P) (l : 3≤x) (r : x<c+1) (p : P x) :
    Return a c (Base a c) (cut a c P x) := by
  have := s.width; have := s.offset
  have m := nStep s l r p
  have n := u.n
  let Q := cut a c P x
  have d : Floor a c Q := u.toFloor.after s (lowerFlag s l (by omega))
  have b : ∀ t, Q t → plain a c t := simple s (fun _ h => u.zone _ h.1) (jayClear s (by omega))
  have e : edge a Q = edge a P := sameEdge s (by omega) (by unfold rim; omega)
  have h := u.h
  have o : O a c Q = O a c P := cPop (by omega) (by omega)
  have v := u.o
  have w : N c Q%2=1 := by unfold Q; omega
  have t : ∃ y, (y=1 ∨ y=2) ∧ Q y ∧
      (front (cut a c Q y)=5 ∧ back a (cut a c Q y)=15 ∨
       front (cut a c Q y)=3 ∧ back a (cut a c Q y)=23) := by
    unfold edge at e h
    obtain ⟨i,j⟩ := pin1 s d
    obtain ⟨g,k⟩ := pin2 s d
    have := proper Q (a+1)
    have := proper Q a
    by_cases v' : bit Q a=1
    · exact ⟨1,.inl rfl,d.three.2.1,.inl ⟨i,by omega⟩⟩
    exact ⟨2,.inr rfl,d.three.2.2,.inr ⟨g,by omega⟩⟩
  obtain ⟨y,v',h',q⟩ := t
  change Return a c (Base a c) Q
  refine .inr ⟨_,h',.inr (terminal s ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩)⟩
  · intro z p'
    have g := b z p'.1; have e' := p'.2
    unfold plain at g; unfold D at e'; unfold middle; omega
  · omega
  · unfold N; rw [cPop (by omega) (by omega)]; exact w
  · omega
  · left
    refine ⟨by unfold normal; omega,?_⟩
    unfold O; rw [cPop (by omega) (by omega)]; change O a c Q%2=0; omega
  · have g : W a c (cut a c Q y)=0 := by
      apply pop0; intro t i j p'
      have k := b t p'.1; unfold plain at k; omega
    rw [g]
  intro ne
  apply False.elim; apply ne
  apply pop0; intro t i j p'
  have k := b t p'.1; unfold plain at k; omega

theorem standardOne (s : Size a c) (u : Shut a c P) (d : Floor a c P)
    (b : ∀ x, P x → plain a c x ∨ Jay a c x) (n : N c P%2=0) (o : O a c P%2=0)
    (j : jCount a c P%2=0) (h : edge a P=0) (t : toe a P=0) (z : Z a c P%2=0) :
    Good a c P := by
  refine one s ⟨u,(front7 _).mpr d.three,b,j,n,o,?_,z⟩
  rw [d.mask s,t]
  unfold edge at h
  unfold tiny; omega

theorem baseQ (s : Size a c) (u : Base a c P) (l : a-3≤x) (r : x<a) (p : P x) :
    Return a c (Base a c) (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases g : Five.small (front (cut a c P x)) (back a (cut a c P x))
  · have f := (front7 _).mpr u.toFloor.three
    have t : toe a P=0 := by
      have b := bit01 P (a+2)
      by_cases h : toe a P=1
      · exact False.elim ((pinQ s u.toFloor l r (.inl h)) g)
      unfold toe at *; omega
    have e := u.h
    have m : back a P=15 ∨ back a P=23 ∨ back a P=31 := by
      rw [u.toFloor.mask s,t]; unfold edge at e
      have := bit01 P a; have := bit01 P (a+1); omega
    have w := (maskMove s f l (by omega) p g).2 m r
    have k : edge a P=1 := by
      have b := eraseOne s (x-(a-3)) (by omega) (P:=P) (by rwa [show a-3+(x-(a-3))=x by omega])
      rw [show a-3+(x-(a-3))=x by omega] at b
      have z : x-(a-3)=0 ∨ x-(a-3)=1 ∨ x-(a-3)=2 := by omega
      have u' := u.toFloor.mask s
      unfold edge at *
      unfold twoBit at w
      rcases z with z|z|z <;> rw [z] at b <;> omega
    have z := u.z; rw [k] at z
    obtain ⟨y,i,j,b⟩ := popPoint (show Z a c P≠0 by omega)
    have yy : y≠a+2 := by intro m; subst y; unfold toe at t; rw [bit1 b] at t; omega
    have d := survives (a:=a) (c:=c) (x:=x) b (by omega) (by omega)
    refine .inr ⟨_,d,.inr (one s ⟨(u.shut.after s x).after s y,?_,fun _ h => u.zone _ h.1.1,?_,?_,?_,?_,?_⟩)⟩
    · rw [frontEq s (by omega),frontEq s (by omega),f]
    · rw [jayStay s (by omega) (by unfold Jay; omega),jayStay s (by omega) (by unfold Jay; omega)]
      exact u.j
    · unfold N; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.n
    · rw [stayO s (by omega),stayO s (by omega)]; exact u.o
    · rw [backEq s (by omega) (by omega)]; exact .inr (.inr (.inr w))
    have b1 : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
    have b2 : Z a c (cut a c (cut a c P x) y)+1=Z a c (cut a c P x) := dPop (by omega) i j d
    omega
  exact .inl (.inl g)

end
end EdgePass
