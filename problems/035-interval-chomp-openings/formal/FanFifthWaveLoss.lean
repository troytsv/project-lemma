import FanFifthPairs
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

theorem Wave.loss (s : Bounds a c k m) (p : Wave a c k m P) : Loss a c off P := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    have o:=p.oddY
    by_cases z:4*a<x
    · exact (p.south s v z).reject ⟨v,r⟩
    by_cases e:pop (cut a c P x) (4*a+k+5) (4*a+k+(m-2)+1)=0
    · obtain ⟨y,l,h,u⟩:=popPoint (by omega:pop P (4*a+k+5) (4*a+k+(m-2)+1)≠0)
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤y)
      refine p.reduce s (by omega) (by omega) u v (by omega) ?_ ⟨v,r⟩
      intro z b;rcases p.tail z b.1 with g|⟨g,m₁⟩
      · exact .inl g
      have w:=popDrop (Q:=fun w=>cut a c P x w ∧ w≠z) g
        (by omega:z<4*a+k+(m-2)+1) b (by intros;rfl)
      omega
    obtain ⟨y,l,h,u,firstY⟩:=popMin e
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤y)
    by_cases d:x≤3*a
    · exact p.low s v d (by omega) (by omega) u ⟨v,r⟩
    by_cases a₀:x=4*a
    · subst x;exact (p.aZero s).reject ⟨v,r⟩
    by_cases y:x=3*a+2
    · subst x;exact (p.two s (by omega) (by omega) u.1).reject ⟨v,r⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    have d₁:i≠1:=by intro q;subst i;exact p.q1 v
    have d₂:i≠4:=by intro q;subst i;exact p.e v
    have t₀:i<k+m-1:=by
      apply Nat.lt_of_not_ge;intro f
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤i)
      exact p.hm i (by omega) (by omega) v
    have d₃:=u.2;unfold D at d₃
    by_cases b:pop (cut a c P (3*a+i)) (4*a+k+5) (4*a+k+(m-2)+1)%2=0
    · exact (p.enter s v (by omega) (by omega) b).reject ⟨v,r⟩
    have early (t) (ha:5≤t) (z:t<j):=firstY (4*a+k+t) (by omega) (by omega)
    by_cases jump:i=3 ∨ i+1=j ∧ i%2=1 ∨ k+j<i ∧ i≤k+(m-2)
    · exact p.jump s v (by omega) (by omega) u early jump ⟨v,r⟩
    obtain ⟨z,g,b⟩:=p.pair s v (by omega) (by omega) (by omega) early (by omega) (by omega)
    have dec:=size_down (Q:=Interval.duo a c P (3*a+i) z) (fun _ p=>p.1.1) v
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp r).2 ⟨z,g,ih _ (t ▸ dec) b rfl⟩
#print axioms Wave.loss

end
end Screen.DuoPass.FanFifth
