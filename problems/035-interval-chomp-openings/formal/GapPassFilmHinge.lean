import GapPassFilmShort
import GapPassPair
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem frame (s:Bounds a c k n) (f:Room a c (3*a) P) (q0:P (3*a)) (q1:P (3*a+1))
    (m:¬P (3*a+2)) (u:¬P (3*a+n)) (d:hs a P%2=1)
    (upper:∀ z,n<z → z≤a → P (3*a+z)) (x1:P (4*a+1)) (tip:P (5*a))
    (top:∀ z,P z → 4*a+1<z → z=5*a): Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine GapPass.stable s (v:=false) ⟨f,q0,q1,m,u,fun z l r=>upper _ l (by omega),
    fun h=>by contradiction,?_,?_⟩
  · unfold hs at d
    rw [Rim.popAdd _ (j:=3) (by omega) (by omega),Rim.popAdd _ (l:=3) (j:=n) (by omega) (by omega)] at d
    have p:pop (CrestPass.hole a P) 1 3=1:=by
      refine popSingle (x:=2) (by omega) (by omega) m ?_
      intro z l r g;by_cases h:z=1
      · subst z;exact (g q1).elim
      omega
    have e:pop (CrestPass.hole a P) n (a+1)=1:=by
      refine popSingle (x:=n) (by omega) (by omega) u ?_
      intro z l r g;by_cases h:z=n
      · exact h
      exact (g (upper _ (by omega) (by omega))).elim
    have v:=sumPop (GapPass.row a P) 3 n
    change pop (CrestPass.hole a P) 3 n + pop (GapPass.row a P) 3 n = n-3 at v
    change _ % 2 = 0
    omega
  intro z;constructor
  · intro h;by_cases b:1<z
    · have :=top _ h (by omega);omega
    omega
  rintro (lz|za|g)
  · rcases (by omega:z=0 ∨ z=1) with rfl|rfl
    · rw [show 4*a+0=3*a+a by omega];exact upper _ (by omega) (by omega)
    exact x1
  · rwa [show 4*a+z=5*a by omega]
  have :=g.2;contradiction

variable (s:Bounds a c k n) (p:Deck a c k n 2 P) (l:3≤i) (ij:i<j) (jn:j≤n)
  (q:∀ z,z≤a → (P (3*a+z) ↔ z≠2 ∧ z≠i ∧ z≠j))
  (top:∀ z,P z → 4*a+1<z → 4*a+k+j<z ∧ z≤5*a)
include s p l ij jn q top

theorem Deck.hinge (tip:P (5*a)) (hx:3*a+3≤x) (ux:x≤3*a+n) (h:P x):
    ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have branch:∃ y,3*a+3≤y ∧ y≤3*a+n ∧ y≠x ∧ P y ∧
      (j=n ∨ x=3*a+n ∨ y=3*a+n):=by
    by_cases g:j≠n ∧ x≠3*a+n
    · exact ⟨3*a+n,by omega,by omega,by omega,(q n (by omega)).mpr ⟨by omega,Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le ij jn)),Ne.symm g.1⟩,by omega⟩
    have :∃ t,3≤t ∧ t≤n ∧ 3*a+t≠x ∧ t≠i ∧ t≠j:=by
      by_cases h:3*a+3≠x ∧ 3≠i ∧ 3≠j
      · exact ⟨3,by omega⟩
      by_cases h:3*a+4≠x ∧ 4≠i ∧ 4≠j
      · exact ⟨4,by omega⟩
      by_cases h:3*a+5≠x ∧ 5≠i ∧ 5≠j
      · exact ⟨5,by omega⟩
      exact ⟨6,by omega⟩
    obtain ⟨t,l,r,d,g',h⟩:=this
    exact ⟨3*a+t,by omega,by omega,d,(q t (by omega)).mpr (by omega),by omega⟩
  obtain ⟨y,v,w,e,g,cases⟩:=branch
  have py:cut a c P x y:=⟨g,by unfold D;omega⟩
  refine Answer.reject (y:=y) ⟨h,py,frame s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩
    (fun t=>p.gap t.1.1) ?_ (twice (by omega) (by omega) h (by omega) (by omega) py p.d)
    (fun z l r=>⟨⟨p.upper _ l r,by unfold D;omega⟩,by unfold D;omega⟩)
    ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨tip,by unfold D;omega⟩,by unfold D;omega⟩ ?_⟩
  · intro t;have :=(q n (by omega)).mp t.1.1;unfold duo cut D at t;omega
  intro z t l;have :=top z t.1.1 l;unfold duo cut D at t;omega

#print axioms Deck.hinge
end
end Screen.DuoPass.Film
