import FanFifthBankJoin
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem Bank.loss (s : Bounds a c k m) (p : Bank a c k m i j P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    have play (y) (u:x<5*a) (q:cut a c P x y)
        (b:Bank a c k m i j (Interval.duo a c P x y)) : False := by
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
      have top:=(((p.q _ (by omega)).mp v).2.2.2.resolve_left (by omega)).2
      by_cases g:P (4*a+k+m-1)
      · exact p.finalY s top g ⟨v,r⟩
      exact play _ (by omega) (p.close s top g).1 (p.close s top g).2
    exact p.cross s _ (by omega) (by omega) v w b d y ⟨v,r⟩

theorem even (s : Bounds a c k m) : evenSide a c k m := by
  intro i j P d l u f q t e
  exact Bank.loss (i:=i) (j:=j) s ⟨d,l,u,f,q,t,e⟩

#print axioms even

end
end Screen.DuoPass.FanFifth
