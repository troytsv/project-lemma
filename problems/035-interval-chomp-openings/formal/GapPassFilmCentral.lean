import GapPassFilmSmall
import CoastPassTandemEven
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n j P) (jl:4≤j) (q:∀ z,z≤a → (P (3*a+z) ↔ z≠j))
include s p jl q

omit jl q in
theorem Deck.northEven (l:2≤x) (u:x≤n) (h:P (3*a+x))
    (e:pop (cut a c P (3*a+x)) (4*a+k+1) (5*a+1)%2=0) : Answer a c P (3*a+x) (4*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have jx:j<x:=by
    by_cases z:j<x
    · exact z
    rw [popEq (Q:=P) (by
      intro t l r;exact ⟨fun v=>v.1,fun g=>⟨g,by have :=p.cap _ g;unfold D;omega⟩⟩)] at e
    have :=p.yp;omega
  refine ⟨h,⟨p.head,by unfold D;omega⟩,Tandem.bothEven s (kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ ?_ ?_
    (Narrow.oddPlus (by omega) (by omega) h (by omega) p.d c)
    (fun z l r=>⟨⟨p.upper _ l (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    ⟨j,by omega,by omega,fun t=>p.gap t.1.1⟩⟩
  · rw [Nat.add_assoc]
    exact iff_of_true ⟨⟨by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z g;have :=p.cap _ g.1.1;unfold duo cut D at g;omega
  · have w:=p.xp
    rw [Rim.popAdd _ (j:=4*a+2) (by omega) (by omega),
      popSingle (x:=4*a+1) (by omega) (by omega) p.head (by intros;omega)] at w
    rw [popEq (Q:=P) (by
      intro z l r;unfold duo cut;rw [and_iff_left (by unfold D;omega)]
      exact ⟨fun v=>v.1,fun h=>⟨h,by have :=p.cap _ h;unfold D;omega⟩⟩)]
    omega
  rw [popEq (Q:=cut a c P (3*a+x)) (by intro z l r;exact and_iff_left (by unfold D;omega))]
  exact e

theorem Deck.northOdd (l:2≤x) (u:x≤n) (h:P (3*a+x))
    (e:pop (cut a c P (3*a+x)) (4*a+k+1) (5*a+1)%2=1) : ¬goodAt a c off P (3*a+x):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have xj: x≠j:=(q _ (by omega)).mp h
  obtain ⟨y,t,hxy⟩:∃y t, x=2 ∧ y=3 ∧ t=3 ∨ 3≤x ∧ y=2 ∧ t=x:=by
    by_cases g:x=2
    · exact ⟨3,3,.inl ⟨g,rfl,rfl⟩⟩
    exact ⟨2,x,.inr ⟨by omega,rfl,rfl⟩⟩
  let T:=duo a c P (3*a+x) (3*a+y)
  have py:cut a c P (3*a+x) (3*a+y):=⟨(q y (by omega)).mpr (by omega),by unfold D;omega⟩
  have top (z) (g:T z) (r:4*a+1<z):4*a+k+max t j<z ∧ z≤5*a:=by
    have :=p.cap _ g.1.1;unfold T duo cut D at g;omega
  refine Answer.reject (y:=3*a+y) ⟨h,py,Deck.small s (P:=T)
    ⟨kept s.toSize p.f (by omega) (by omega),by omega,
      ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,
      by omega,by omega,?_,fun z l r=>⟨⟨p.upper _ l r,by unfold D;omega⟩,by unfold D;omega⟩,
      twice (by omega) (by omega) h (by omega) (by omega) py p.d,
      ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩
    (i:=min t j) (j:=max t j) (by omega) (by omega) (by omega) ?_ top⟩
  · unfold T duo cut D;omega
  · intro z g;by_cases r:4*a+1<z
    · have :=top _ g r;omega
    omega
  · rw [popSingle (x:=4*a+1) (by omega) (by omega) ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩]
    intro z l r g;by_cases v:4*a+1<z
    · have :=top _ g v;omega
    omega
  · rw [popEq (Q:=cut a c P (3*a+x))]
    · exact e
    intro z l r;exact ⟨fun v=>v.1,fun g=>⟨g,by have :=p.cap _ g.1;unfold D;omega⟩⟩
  intro z r;unfold T duo cut D;rw [q _ r];omega

#print axioms Deck.northOdd
#print axioms Deck.northEven
end
end Screen.DuoPass.Film
