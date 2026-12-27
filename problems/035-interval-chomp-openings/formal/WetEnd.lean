import WetEndMove
import WetEndFirst
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Row.loss (s : Bounds a c k m) (p : Row a c k m i v P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction t : count P (5*a) using Nat.strongRecOn generalizing i P with
  | ind n ih =>
    have :=p.pos
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,r⟩
    by_cases d:x≤3*a
    · have h:P (3*a):=p.left 0 (by omega)
      have h₁:P (3*a+1):=p.left _ (by omega)
      rcases p.safe s with v|v
      · exact Narrow.allLow s p.f h h₁ v _ d ⟨q,r⟩
      exact Narrow.Shift.allLow s p.f h h₁ v _ d ⟨q,r⟩
    by_cases e:x=3*a+1
    · subst x;exact (p.first s).reject ⟨q,r⟩
    by_cases u:4*a<x
    · exact (p.upper s u q).reject ⟨q,r⟩
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases b:pop P (4*a+1) (4*a+min x (k+2))%2=1
    · exact (p.cross s (by omega) (by omega) q b).reject ⟨q,r⟩
    obtain ⟨z,y,g,h⟩:=p.next s (by omega) q b
    have dec := size_down (Q:=duo a c P (3*a+x) y) (fun _ p=>p.1.1) q
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp r).2 ⟨y,g,ih _ (t ▸ dec) h rfl⟩

end
end Screen.Coast.Wet

namespace Screen.Coast
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k m i : Nat} {P : Board}

theorem wetEnd (s:Bounds a c k m) (f:Room a c (3*a) P) (l:2≤i) (u:i≤m-4) (e:i%2=0)
    (q:∀ z,z≤a → (P (3*a+z) ↔ z≠k+2 ∧ z≠k+(m-1) ∧ z≠k+m))
    (cap:∀ z,P z → z<4*a+k+2) (head:∀ z,1≤z → z<i → P (4*a+z))
    (gap:¬P (4*a+i)) (odd:pop P (4*a+1) (4*a+k+2)%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have full (z) (v:z≤k+1) : P (3*a+z) := (q z (by omega)).mpr (by omega)
  refine Wet.Row.loss (i:=i) (v:=i) s ⟨f,l,by omega,u,e,e,fun _ h=>full _ (by omega),
    full _ (by omega),fun _ _ h _ _=>full _ (by omega),
    ⟨0,fun _ _ h _=>full _ (by omega)⟩,(q _ (by omega)).mpr (by omega),
    fun p=>((q _ (by omega)).mp p).2.1 rfl,fun p=>((q _ (by omega)).mp p).2.2 rfl,
    by rw [show 4*a=3*a+a by omega,q a (by omega)];omega,?_,cap,head,?_,odd⟩
  · have b (z) (v:z≤a) : hole a P z ↔ z=k+2 ∨ z=k+(m-1) ∨ z=k+m := by
      rw [CrestPass.hole,q _ v];omega
    unfold Screen.DuoPass.FifthHigh.hs
    rw [Rim.popAdd _ (j:=k+(m-1)) (by omega) (by omega),
      popSingle (x:=k+2) (by omega) (by omega) ((b _ (by omega)).mpr (by omega))
        (by intro z l u p;have :=(b _ (by omega)).mp p;omega),
      Rim.popAdd _ (j:=a) (by omega) (by omega),
      popfull (by intro z l u;exact (b _ (by omega)).mpr (by omega)),
      pop0 (by intro z l u p;have :=(b _ (by omega)).mp p;omega)]
    omega
  intro z p d
  have : z≠4*a+i:=by rintro rfl;exact gap p
  exact ⟨by omega,rfl,full⟩

#check wetEnd
#print axioms wetEnd
end
end Screen.Coast
