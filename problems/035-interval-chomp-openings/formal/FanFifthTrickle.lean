import FanFifthWave
import EdgeFifthShift
import ArchRelayExits
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem Pool.trickle (s : Bounds a c k m) (p : Pool a c k m P) (n:¬P (2*a+(k+m)))
    (l:2≤i) (h:i<m-1) : Answer a c P (2*a+(k+i)) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e;have :=s.odd
  let R:=cut a c P (2*a+(k+i))
  have d:R (2*a):=⟨p.d 0 (by omega),by unfold D;omega⟩
  have b:R (3*a):=⟨p.q0,by unfold D;omega⟩
  have v:R (2*a+(k+(m-1))):=⟨p.d _ (by omega),by unfold D;omega⟩
  refine ⟨p.d _ (by omega),Relay.generator s.toSize (p.f.keep s.toSize (by omega))
    (d:=false) (e:=true) ?_ ?_ ?_ (by rw [bit1 b];decide)⟩
  · intro y i j _ e
    have w : y=2*a := by
      by_cases g : 2*a<y
      · exact False.elim (e _ (by omega) g d)
      omega
    simp;omega
  · intro y l u t e
    have w:y=2*a+(k+(m-1)):=by
      by_cases z:y<2*a+(k+(m-1))
      · exact False.elim (e _ z (by omega) v)
      have n₁ : y≠2*a+(k+m):=by intro q;rw [q] at t;exact n t.1
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · have v:pop R (2*a+k+(1+1)) (3*a)+2=3*a-(2*a+k+(1+1)):=by
      refine pairPop (i:=2*a+(k+i)) (j:=2*a+(k+m)) (by omega) (by omega) (by omega)
        (by omega) (by omega) ?_
      intro z l u
      constructor
      · exact fun t=>⟨fun g=>t.2 (.inl g.symm),fun g=>by subst z;exact n t.1⟩
      rintro ⟨g,h⟩
      obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:2*a≤z)
      exact ⟨p.d _ (by omega),by unfold D;omega⟩
    simp [R] at v ⊢;omega
  · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
      (by intro;intros;omega)];rfl
  rw [pop0 (by intros;omega)];rfl

theorem Pool.room (s : Bounds a c k m) (p : Pool a c k m P) (n:P (2*a+(k+m))) : Room a c (3*a) P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine ⟨p.f,?_⟩
  intro z l h
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases b:z=k+m
  · rwa [b]
  exact p.d _ (by omega)

theorem Pool.flow (s : Bounds a c k m) (p : Pool a c k m P) (n:P (2*a+(k+m))) (pt:P (4*a+k+u))
    (l:5≤u) (hu:u≤m-2) (t:u<i) (h:i<m) : ¬goodAt a c off P (2*a+(k+i)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let o:=decide (pop P (3*a+2) (3*a+(m-3)+1)%2=1)
  exact (northN s (p.room s n) p.q0 p.q1 (by omega) h (p.cover s pt (by omega) (by omega))
    (fun _ b h=>p.cover s pt (by omega) (by omega)) o (by
      unfold o;by_cases v:pop P (3*a+2) (3*a+(m-3)+1)%2=1 <;> simp [v] <;> omega)).reject

end
end Screen.DuoPass.FanFifth
