import CrestPassDawnBounce
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem bright (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (h : Odd a c k P) (z : Sunny a k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have pair (x) (p : P x) (l : 4*a+k<x) : Answer a c P (3*a+1) x := by
      have f:=h.toRail.after s h.parQ h.parY h.absent l p
      have u : x<5*a:=by have :=h.top _ p (by omega);omega
      have j : x≠4*a+k+1 := by
        intro e;subst x;exact h.absent (h.toRail.link s p (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega))
      refine ⟨h.q1,⟨p,by unfold D;omega⟩,shiny s f ?_⟩
      obtain ⟨full,i,⟨l',u',t',e⟩,o⟩:=z
      exact ⟨fun j l u=>⟨⟨full _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
        i,⟨l',u',⟨⟨t',by unfold D;omega⟩,by unfold D;omega⟩,
          fun j l u p=>e _ l u p.1.1⟩,o⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q1 (h.toRail.mid s h.parY _ (by omega) (by omega))
        x l ⟨p,d⟩
    by_cases w : 4*a≤x
    · rcases h.top _ p w with rfl|⟨a',b⟩
      · exact h.tipExit s g ⟨p,d⟩
      exact ((pair _ p a').flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases a' : i=1
    · subst i
      have e:=h.parY;unfold ys at e
      obtain ⟨y,l,u,q⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
      exact (pair _ q (by omega)).reject ⟨p,d⟩
    by_cases f : ys a k (cut a c P (3*a+i))%2=0
    · exact (h.toRail.aim s g h.parQ h.parY h.absent (by omega) (by omega) p f).reject ⟨p,d⟩
    have rail:=h.toRail.trim s (by omega : 3*a+2≤3*a+i) (by omega) (.inl (by omega))
    have par : hs a (cut a c P (3*a+i))%2=0 := by
      rw [dual s p (by omega) (by omega)];have :=h.parQ;omega
    obtain ⟨j,q,r⟩:=bounce s rail par (by omega) (fun r=>h.absent r.1)
    refine (Interval.recursion.mp d).2 ⟨_,q,?_⟩
    rcases r with r|⟨r,z'|z'⟩
    · exact r
    case inr.inr => exact r.loss s g t z'
    have dec:=size_down (Q:=duo a c P (3*a+i) (3*a+j)) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact ih _ (n ▸ dec) r z' rfl


#print axioms bright
end Dawn

end
end Screen.DuoPass.FifthHigh
