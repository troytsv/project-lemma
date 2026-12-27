import FanFifthStill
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

theorem Pool.loss (s : Bounds a c k m) (p : Pool a c k m P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    by_cases h:4*a<x
    · obtain ⟨y,q,b⟩:=p.next s v h
      have dec:=size_down (Q:=Interval.duo a c P x y) (fun _ p=>p.1.1) v
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by have :=p.tail _ v;omega)
      exact (recursion.mp r).2 ⟨y,q,ih _ (t ▸ dec) b rfl⟩
    by_cases surv : ∃ u, 5≤u ∧ u≤m-2 ∧ cut a c P x (4*a+k+u)
    case neg =>
      have eq : cut a c (GapPass.short a P) x=cut a c P x := by
        funext z;apply propext
        refine ⟨fun b=>⟨b.1.1,b.2⟩,fun b=>⟨⟨b.1,?_⟩,b.2⟩⟩
        rcases p.tail z b.1 with l|⟨l,u⟩
        · exact l
        obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
        exact False.elim (surv ⟨i,by omega,by omega,b⟩)
      exact (recursion.mp (p.shore s)).2 ⟨x,⟨v,by omega⟩,by rwa [eq]⟩
    obtain ⟨u,b,d,w⟩:=surv
    by_cases l:x<3*a
    · exact p.low s v l b d w ⟨v,r⟩
    exact p.under s v (by omega) (by omega) b d w ⟨v,r⟩

structure Wave (a c k m : Nat) (P : Board) : Prop extends Form a k m P where
  f : Room a c (3*a) P
  tail : ∀ y, P y → y≤4*a ∨ 4*a+k+5≤y ∧ y≤4*a+k+(m-2)
  a0 : P (4*a)
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  q2 : P (3*a+2)
  qh : ∀ j, m-1≤j → j≤m → P (3*a+j)
  h : ∀ j, 1≤j → j≤2 → P (3*a+(k+j))
  hm : ∀ j, m-1≤j → j≤m → ¬P (3*a+(k+j))
  center : ∀ j, m<j → j≤k → P (3*a+j)
  oddY : pop P (4*a+k+5) (4*a+k+(m-2)+1)%2=1

theorem Wave.odd (s : Bounds a c k m) (p : Wave a c k m P) : mass a k P (m-2)%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  have q:pop P (3*a+5) (3*a+(m-2)+1)%2=0:=by
    rw [show 3*a+(m-2)+1=3*a+5+2*((m-6)/2) by omega]
    apply Y.pairedCount
    intro j h
    rw [Nat.add_assoc (3*a),Nat.add_assoc (3*a) _ 1]
    exact p.twin _ (by omega) (by omega) (by omega)
  have z:pop P (3*a+3) (3*a+5)=1:=by
    apply popSingle (by omega) (by omega) p.b
    intro i l h v;rcases (by omega:i=3*a+3 ∨ i=3*a+4) with rfl|rfl
    · rfl
    exact False.elim (p.e v)
  unfold mass
  rw [Rim.popAdd _ (j:=3*a+5) (by omega) (by omega),z,popfull (l:=3*a+k+3)]
  · omega
  intro z b d
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a+k≤z)
  rw [Nat.add_assoc];exact p.high _ (by omega) (by omega)

#print axioms Pool.loss

end
end Screen.DuoPass.FanFifth
