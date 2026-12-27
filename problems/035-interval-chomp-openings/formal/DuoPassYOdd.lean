import DuoPassYYield
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem runOdd (s : Bounds a c k m) (n : EvenY a c k m) (g : OpenOdd a c k m P) :
    Loss a c off P := by
  suffices ∀ b, ∀ {W}, OpenOdd a c k m W → block a W ≤ b → Loss a c off W from
    this _ g (Nat.le_refl _)
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro W p d
    have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
    apply recursion.mpr
    refine ⟨fun z=>z,?_⟩
    rintro ⟨x,w,l⟩
    by_cases j : x≤3*a
    · exact Narrow.allLow s p.f p.q0 p.q1 (p.mid s _ (by omega) (by omega)) x j ⟨w,l⟩
    by_cases j' : x=3*a+1
    · subst x
      obtain ⟨y,u,v,t⟩:=popPoint (show pop W (4*a+k+3) (5*a)≠0 by have :=p.odd;omega)
      exact (recursion.mp l).2 ⟨y,⟨t,by unfold D;omega⟩,wing s n p u v t⟩
    by_cases y : x=3*a+2
    · exact p.q2 (by rwa [←y])
    by_cases e : 4*a+1<x
    · have v := (p.t x w).resolve_left (by omega)
      have z := wing s n p v.1 v.2 w
      rw [Layers.swap] at z
      exact (recursion.mp l).2 ⟨_,⟨p.q1,by unfold D;omega⟩,z⟩
    by_cases v : x=4*a+1
    · subst x
      have v : W (3*a+(m+1)) := p.mid s _ (by omega) (by omega)
      have h : pop (cut a c W (3*a+(m+1))) (4*a+k+3) (5*a)%2=0 := by
        rw [pop0 (by intro z l u t;exact t.2 (by unfold D;omega))]
      have z := punch s n p (by omega) (by omega) v h
      rw [Layers.swap] at z
      exact (recursion.mp l).2 ⟨_,⟨v,by unfold D;omega⟩,z⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases u : pop (cut a c W (3*a+i)) (4*a+k+3) (5*a)%2=0
    · exact (recursion.mp l).2 ⟨_,⟨p.x1,by unfold D;omega⟩,punch s n p (by omega) (by omega) w u⟩
    obtain ⟨y,py,po,lt⟩:=neighbor s p (by omega) (by omega) w (by omega)
    exact (recursion.mp l).2 ⟨_,py,ih _ (Nat.lt_of_lt_of_le lt d) po (Nat.le_refl _)⟩

theorem singleWith (n : EvenY a c k m)
    (f : Room a c (3*a) P)
    (t : ∀ z, P z → z≤4*a ∨ (4*a+k+3≤z ∧ z<5*a)) (o : pop P (4*a+k+3) (5*a)%2=0)
    (l : 3≤j) (u : j≤a) (q : ∀ b, b≤a → (P (3*a+b) ↔ b≠2 ∧ b≠j)) : Loss a c off P := by
  refine n.rough f ((q 0 (by omega)).mpr (by omega)) ((q 1 (by omega)).mpr (by omega))
    (mt (q _ (by omega)).mp (by omega)) t
    ⟨fun _=>True,⟨fun _ _ _ _=>Iff.rfl,fun _ _ _ _=>Iff.rfl,fun _ _ _=>trivial⟩,
    j,l,u,trivial,?_⟩ o
  intro z l u;rw [q _ u];simp only [true_and];omega

#print axioms runOdd
#print axioms singleWith

end
end Screen.DuoPass.Y

