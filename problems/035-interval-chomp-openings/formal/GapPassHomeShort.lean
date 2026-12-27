import GapPassHomeSlide
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur

theorem Column.play (s:Bounds a c k n) (p:Column a c k n i b P):Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a) using Nat.strongRecOn generalizing P b with
  | ind t ih =>
    have :=p.idx;have :=p.u
    have v:=p.toRailQ
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    by_cases high:4*a<x
    · exact ((v.pivot s p.idx p.top h high).flip (by unfold D;omega)).reject ⟨h,d⟩
    by_cases low:x≤3*a
    · exact v.low s low ⟨h,d⟩
    by_cases first:x=3*a+1
    · subst x;exact v.one s ⟨h,d⟩
    have :x≠4*a:=fun e=>p.absent (e ▸ h)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases e:j<b ∧ j%2=1
    · obtain ⟨py,r⟩:=v.slide s h (by omega) (by omega) e.2 (fun z l=>p.base _ (by omega))
        (fun z l u=>(p.top _ l).mpr (by omega))
      have dec:=size_down (Q:=duo a c P (3*a+j) (3*a+(j-1))) (fun _ p=>p.1.1) h
        (fun t=>t.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp d).2 ⟨_,py,ih _ (w ▸ dec) r rfl⟩
    refine (v.peel s h (by omega) (by omega) (b:=min j b) (by omega) ?_).reject ⟨h,d⟩
    intro z l;rw [cut,p.top _ l];unfold D;omega

theorem RailQ.small (s:Bounds a c k n) (p:RailQ a c k n i P)
    (h:P (3*a+t)) (l:3≤t) (u:t<i) (e:t%2=1)
    (base:∀ z,z<t → P (3*a+z))
    (top:∀ z,4*a<z → z<4*a+t → P z) : ¬goodAt a c off P (3*a+t):=by
  obtain ⟨py,r⟩:=p.slide s h l u e base top
  exact Answer.reject (y:=3*a+(t-1)) ⟨h,py,r.play s⟩
#print axioms Column.play
#print axioms RailQ.small
end Shade
end
end Screen.DuoPass.Film
