import ForkDryFanCross
import CoastPassHWater
import ZeroPassPaired
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

open EdgeFifth.Solo
open FifthHigh
theorem Lake.edge (s:Bounds a c k m) (d:Slant.Last a c k m) (p:Lake a c k m i j P) :
    ¬goodAt a c off P (3*a+(k+m-1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have eq (z) (l:z≤a): P (3*a+z) ↔ z≠1 ∧ z≠2 ∧ z≠3 ∧ z≠k+m := by
    by_cases v:z=a
    · subst z;rw [show 3*a+a=4*a by omega];exact iff_of_true p.top (by omega)
    rw [p.q z (by omega)];simp [p.top];omega
  let x:=3*a+(k+m-1)
  have v:P x:=(eq _ (by omega)).mpr (by omega)
  have e:=p.e
  by_cases t:P (4*a+k+m-1)
  · rintro ⟨_,w⟩
    apply Film.High.h30 (P:=cut a c P x) s d _ _ _ _ w
    · refine ⟨p.f.toReady.keep s.toSize (by unfold x;omega),?_⟩
      intro z l u;exact ⟨p.f.haveAt _ l u,by unfold D x;omega⟩
    · intro z b;unfold cut;rw [eq _ b];unfold D x;omega
    · intro z h;have :=p.t _ h.1;have :=h.2;unfold D x at this;omega
    have z:=popDrop (P:=P) (Q:=cut a c P x) (l:=4*a+k+3+1) (r:=4*a+k+m)
      (x:=4*a+k+m-1) (by omega) (by omega) t (by
        intro z b h;unfold cut;apply and_congr_right;intro;unfold D x;omega)
    rw [show i=3 by omega] at e;omega
  let R:=Interval.duo a c P x (4*a)
  have hs : Narrow.even a P := by
    unfold Narrow.even
    rw [Rim.popAdd _ (j:=4) (by omega) (by omega),popfull
      (by intro z l u;rw [CrestPass.hole,eq z (by omega)];omega),
      popSingle (x:=k+m) (by omega) (by omega)
       (by rw [CrestPass.hole,eq _ (by omega)];omega)
       (by intro z b h;rw [CrestPass.hole,eq _ (by omega)];omega)]
  apply Answer.reject (y:=4*a)
  refine ⟨v,⟨p.top,by unfold D;omega⟩,paired (P:=R) s
    (kept s.toSize p.f (by unfold x;omega) (by omega))
    ⟨⟨p.q0 s,by unfold D x;omega⟩,by unfold D;omega⟩
    (fun z=>((eq 1 (by omega)).mp z.1.1).1 rfl)
    (fun y l u=>⟨⟨(eq _ (by omega)).mpr (by omega),by unfold D x;omega⟩,by unfold D;omega⟩)
    (fun z r b=>by have :=p.t _ r.1.1;omega)
    (Narrow.two (by unfold x;omega) (by unfold x;omega) (by omega) (by omega)
      v p.top (by unfold x;omega) hs c) ?_
    (iff_of_false (fun h=>h.2 (.inl rfl)) (fun h=>((eq _ (by omega)).mp h.1.1).2.2.2 rfl))
    (by intro h;have :=p.t _ h.1.1;omega)⟩
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
    pop0 (l:=4*a+k+1) (by intro z v w r;have :=p.t _ r.1.1;omega),Nat.zero_add,
    Rim.popAdd _ (j:=4*a+k+m) (by omega) (by omega),
    pop0 (l:=4*a+k+m) (by intro z v w r;have :=p.t _ r.1.1;omega),Nat.add_zero,
    popEq (Q:=P)]
  · exact p.e
  intro z l u;by_cases h:z=4*a+k+m-1
  · subst z;exact iff_of_false (fun v=>t v.1.1) t
  exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D x;omega⟩,by unfold D;omega⟩⟩

theorem Lake.loss (s : Bounds a c k m) (sl:Slant.Last a c k m) (p : Lake a c k m i j P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    have play (y) (u:x<5*a) (q:cut a c P x y)
        (b:Lake a c k m i j (Interval.duo a c P x y)) : False := by
      have dec:=size_down (Q:=Interval.duo a c P x y) (fun _ p=>p.1.1) v
        (fun p=>p.1.2 (.inl rfl)) (5*a) u
      exact (recursion.mp r).2 ⟨y,q,ih _ (t ▸ dec) b rfl⟩
    by_cases h:4*a<x
    · obtain ⟨y,q,b⟩:=p.next s v h
      exact play y (by have :=p.t _ v;omega) q b
    by_cases surv : ∃ u, i<u ∧ u<m ∧ cut a c P x (4*a+k+u)
    case neg =>
      have eq : cut a c (GapPass.short a P) x=cut a c P x := by
        funext z;apply propext
        refine ⟨fun b=>⟨b.1.1,b.2⟩,fun b=>⟨⟨b.1,?_⟩,b.2⟩⟩
        rcases p.t z b.1 with l|⟨l,u⟩
        · exact l
        obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
        exact False.elim (surv ⟨i,by omega,by omega,b⟩)
      exact (recursion.mp (p.short s)).2 ⟨x,⟨v,by omega⟩,by rwa [eq]⟩
    obtain ⟨u,b,d,w⟩:=surv
    by_cases l:x≤3*a
    · exact p.low s l w b d ⟨v,r⟩
    by_cases z:x=4*a
    · subst x;exact (p.a0 s v).reject ⟨v,r⟩
    by_cases y:x=3*a+(k+m-1)
    · subst x
      exact p.edge s sl ⟨v,r⟩
    exact p.cross s _ (by omega) (by omega) v w b d y ⟨v,r⟩

#print axioms Lake.loss

end
end Screen.DuoPass.FanFifth.WideSplit

