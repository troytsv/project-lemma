import FanFifthShallow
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

theorem Bank.finalY (s : Bounds a c k m) (p : Bank a c k m i j P) (top:P (4*a)) (last:P (4*a+k+m-1)) :
    ¬goodAt a c off P (3*a+(k+m-1)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=s.e
  by_cases e:j=2
  · exact (p.second s e top).reject
  obtain ⟨z,a₁,a₂,b,dz⟩:=popOther (by omega) (by omega) last p.e
  have g:=popDrop (P:=P) (Q:=fun t=>P t ∧ t≠z)
    (l:=4*a+k+i+1) (r:=4*a+k+m-1) (x:=z) a₁ (by omega) b (by intros;rfl)
  obtain ⟨w,l,r,h,d⟩:=popMin (by omega:pop P (4*a+k+i+1) (4*a+k+m-1)≠0)
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤w)
  have early (z) (b:i<z) (t:z<u) := d (4*a+k+z) (by omega) (by omega)
  have step (x:Nat):=p.lane (u:=u) (x:=x) s (by omega) top (by omega) (by omega) h early
  by_cases k₁:i=4
  · by_cases k₂:u=m-2
    · exact (step (m-3) (by omega) (by intro z l g e;omega)).reject
    exact (step (k+u+1) (by omega) (by intro z l g e;omega)).reject
  by_cases z:j%2=0
  · exact (step (j-1) (by omega) (by intro z l g e;omega)).reject
  exact (step (j+1) (by omega) (by intro z l g e;omega)).reject

theorem Bank.close (s : Bounds a c k m) (p : Bank a c k m i j P) (top:P (4*a)) (last:¬P (4*a+k+m-1)) :
    cut a c P (3*a+(k+m-1)) (4*a) ∧
      Bank a c k m i j (Interval.duo a c P (3*a+(k+m-1)) (4*a)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  let R:=Interval.duo a c P (3*a+(k+m-1)) (4*a)
  have no:¬R (4*a):=fun v=>v.2 (.inl rfl)
  refine ⟨?_,⟨p.keys,p.l,p.u,kept s.toSize p.f (by omega) (by omega),?_,fun _ v=>p.t _ v.1.1,?_⟩⟩
  · exact ⟨top,by unfold D;omega⟩
  · intro z v;change R (3*a+z) ↔ _
    change ¬Interval.duo a c P (3*a+(k+m-1)) (4*a) (4*a) at no
    simp only [no,and_false,or_false]
    unfold R Interval.duo cut D;rw [p.q z v];omega
  rw [popEq (Q:=P)];exact p.e
  intro z l u;by_cases h:z=4*a+k+m-1
  · subst z;exact iff_of_false (fun v=>last v.1.1) last
  exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩

end
end Screen.DuoPass.FanFifth
