import NearLineMiddleProtectedRepair
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Balance (a j : Nat) (P : Board) : Prop := T a P a%2=0 ∧ pop P (3*a) (3*a+j)%2=0

theorem retain (s : Size a c) (u : Shield a c j (c-2) P) (b : 2*a+(c-2)≤x) :
    Shield a c j (c-2) (cut a c P x) := by
  have := s.width;have := s.offset
  refine ⟨u.toFrame.keep (by omega),u.start,u.stop,?_,fun z h=>u.bound z h.1,u.pos,u.even,.inl rfl,?_⟩
  · intro y v;rw [←u.row y v];exact ⟨fun h=>h.1,fun h=>survives h (by omega) (by omega)⟩
  intro y v;rw [←u.short y v];exact ⟨fun h=>h.1,fun h=>survives h (by omega) (by omega)⟩

theorem disturb (s : Size a c) (u : Shield a c j (c-2) P) (b : 2*a+(c-2)≤x) (p : P x)
    (h : Balance a j P) : ¬Balance a j (cut a c P x) := by
  have := s.width; have := u.stop; have := u.bound x p
  unfold Balance T at *
  by_cases d : 3*a≤x
  · have := dPop (a:=a) (c:=c) (l:=3*a) (r:=3*a+j) (by omega) d (by omega) p;omega
  have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (by omega) (by omega) (by omega) p;omega

theorem respond (s : Size a c) (u : Shield a c j (c-2) P) (h : ¬Balance a j P) :
    ∃ x, 2*a+(c-2)≤x ∧ P x ∧ Balance a j (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := u.stop;have := u.start
  unfold Balance T at *
  by_cases ec : pop P (2*a) (2*a+a)%2=0
  · obtain ⟨x,b,v,p⟩ := popPoint (show pop P (3*a) (3*a+j)≠0 by omega)
    have := dPop (a:=a) (c:=c) (l:=3*a) (r:=3*a+j) (by omega) b v p
    exact ⟨x,by omega,p,by rw [cPop (by omega) (by omega)];exact ec,by omega⟩
  have fromD : ∀ x, 3*a≤x → P x → 2*a+(c-2)≤x-a ∧ x-a<3*a ∧ P (x-a) := by
    intro x b p;have := u.bound _ p
    exact ⟨by omega,by omega,u.field.2.2 x p _ (.inr (by omega)) (by unfold D; omega)⟩
  by_cases em : pop P (3*a) (3*a+j)=0
  · have e := u.prefixC (i:=c-2) (by omega)
    unfold T at e
    have := Gap.add P (l:=2*a) (j:=2*a+(c-2)) (r:=2*a+a) (by omega) (by omega)
    obtain ⟨x,b,v,p⟩ := popPoint (show pop P (2*a+(c-2)) (2*a+a)≠0 by omega)
    have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (by omega) (by omega) v p
    exact ⟨x,b,p,by omega,by rw [pop0 (fun _ l v q=>popVoid em l v q.1)]⟩
  by_cases ed : pop P (3*a) (3*a+j)%2=0
  · obtain ⟨x,b,v,p,g⟩ := popMin em
    obtain ⟨d,t,q⟩ := fromD x b p
    have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (by omega) (by omega) (by omega) q
    refine ⟨x-a,d,q,by omega,?_⟩
    rw [pop0 (by intro z l r m;have := m.2;unfold D at this;exact g _ l (by omega) m.1)]
  obtain ⟨x,b,v,p,g⟩ := maxPoint em
  obtain ⟨d,t,q⟩ := fromD x b p
  have := dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (by omega) (by omega) (by omega) q
  refine ⟨x-a,d,q,by omega,?_⟩
  have := popDrop (Q:=cut a c P (x-a)) b v p (by
    intro z d t;unfold cut;apply and_congr_right
    intro r;have v : z≤x := Nat.le_of_not_gt (fun m=>g _ m t r)
    unfold D;omega)
  omega

#print axioms respond
#print axioms disturb
end
end NearPass.Guarded.Shield
