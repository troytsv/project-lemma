import FloorBound
import QuietLengths
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
open Blocks

theorem linePop {l u d : Nat} (h : d≤u) (q : ∀ i, l≤i → i<u → (P i ↔ i<d)) :
    pop P l u=d-l := by
  by_cases k : l≤d
  · rw [Gap.add _ (j:=d) k h,popfull (l:=l) (r:=d) (P:=P) (fun i b h1 =>
        (q i b (by omega)).mpr h1),pop0 (l:=d) (r:=u)
        (fun i v f p => by have := (q i (by omega) f).mp p; omega),Nat.add_zero]
  rw [pop0 (fun i b h p => by have := (q i b h).mp p; omega)]
  omega

theorem domain (s : Params a c r m) (u : n≤2*a) : Field a c r (seg n) := by
  refine ⟨s.toRange,fun i d => by unfold seg at d; omega,?_⟩
  intro i d h j l _
  unfold T seg at *; omega

theorem shortSeg (s : Params a c r m) (u : n≤a+r) :
    Loss a c off (seg n) ↔ n%2=0 := by
  have := s.rd; have := s.a0
  have k : high a r (seg n)=0 :=
    pop0 (fun j l _ p => by unfold T seg at p; omega)
  have t : Split a c r (seg n) := by
    refine ⟨domain s (by omega),?_⟩
    intro i _ _ j b _ p; unfold T seg at p; omega
  have b : bot a (seg n)=min n a := by
    rw [bot,linePop (d:=min n a) (by omega) (by intro i _ h; unfold seg; omega),Nat.sub_zero]
  have w : low a r (seg n)=n-a := by
    rw [low,linePop (d:=n-a) (by omega) (by intro i _ h; unfold T seg; omega),Nat.sub_zero]
  rw [loss t,rule,even,odd,k,b,w]; omega

theorem gapSeg (s : Params a c r m) (l : a+r<n) (u : n≤2*a) :
    ¬Loss a c off (seg n) := by
  have := s.rd; have := s.a0; have := s.pos; have := s.even
  have h : Full a c r (seg n) :=
    ⟨domain s u,s.even,s.rd,fun _ w => by unfold seg; omega,fun _ _ _ _ _ => by unfold seg; omega⟩
  have b : bot a (seg n)=a := by rw [bot,popfull (P:=seg n) (by intro _ _ v; unfold seg; omega),Nat.sub_zero]
  have k : low a r (seg n)=r := by
    rw [low,popfull (P:=T a (seg n)) (by intro _ _ v; unfold T seg; omega),Nat.sub_zero]
  have q : high a r (seg n)=n-a-r :=
    linePop (d:=n-a) (by omega) (by intro i _ h; unfold T seg; omega)
  intro y
  obtain ⟨g,v,_⟩ := (full h (by omega)).mp y
  apply v
  have p : T a (seg n) 0 := by unfold T seg; omega
  have e : left a (seg n) 1=1 := popSingle (by omega) (by omega) p (by intro j _ d _; omega)
  have f : right a r (seg n) 1=n-a-(r+1) :=
    linePop (d:=n-a) (by omega) (by intro i _ h; unfold T seg; omega)
  exact ⟨1,0,by omega,⟨by omega,by omega⟩,⟨by omega,p,by intro i k; omega⟩,rfl⟩
end
end Layers
