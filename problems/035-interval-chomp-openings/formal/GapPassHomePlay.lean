import GapPassHomeTall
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

theorem Stack.play (s:Bounds a c k n) (p:Stack a c k n i r P):Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w:count P (5*a) using Nat.strongRecOn generalizing P i r with
  | ind t ih =>
    have :=p.idx;have :=p.high
    by_cases il:4≤i
    case neg=>exact p.two s (by omega)
    have v:=p.lower s il
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,h,d⟩
    have recur {y j b} (l:x<5*a) (g:cut a c P x y) (z:Stack a c k n j b (duo a c P x y)):False:=by
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) h
        (fun m=>m.1.2 (.inl rfl)) (5*a) l
      exact (Interval.recursion.mp d).2 ⟨_,g,ih _ (w ▸ dec) z rfl⟩
    by_cases upper:4*a+2≤x
    · obtain ⟨y,j,g,z⟩:=p.upper s upper h
      exact recur (by have :=p.cap _ h;omega) g z
    by_cases last:x=4*a+1
    · subst x;exact ((p.atLast s).flip (by unfold D;omega)).reject ⟨h,d⟩
    have :x≠4*a:=fun e=>p.absent (e ▸ h)
    by_cases atH:x=3*a+(k+n)
    · subst x;exact (p.atLast s).reject ⟨h,d⟩
    by_cases low:x≤3*a
    · exact v.low s low ⟨h,d⟩
    by_cases first:x=3*a+1
    · subst x;exact v.one s ⟨h,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases near:j≤i+1
    · by_cases odd:j<i ∧ j%2=1
      · exact v.small s h (by omega) odd.1 odd.2 (fun z l=>p.base _ (by omega))
          (fun z l u=>p.head _ l (by omega)) ⟨h,d⟩
      refine (v.peel s h (by omega) (by omega) (b:=min j i) (by omega) ?_).reject ⟨h,d⟩
      intro z l;constructor
      · intro g;have :=p.cap _ g.1;have :z≠4*a+i:=fun e=>p.miss (e ▸ g.1)
        have :=g.2;unfold D at this;omega
      intro g;exact ⟨p.head _ l (by omega),by unfold D;omega⟩
    by_cases high:k+r<j ∧ (j-k)%2=0
    · obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
      obtain ⟨g,z⟩:=p.raise s (by omega:r<b) (by omega) (by omega)
      exact recur (by omega) g z
    exact (p.tall s il h (by omega) (by omega) (by omega)).reject ⟨h,d⟩

#print axioms Stack.play
end Shade
end
end Screen.DuoPass.Film
