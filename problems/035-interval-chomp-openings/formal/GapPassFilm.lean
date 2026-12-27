import GapPassFilmPlay
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem gap (s : Bounds a c k n) (f : Room a c (3*a) P)
    (il : 4≤i) (ij : i≤j) (ju : j≤n) (_e : i%2=0)
    (q : ∀ z,z≤a → (P (3*a+z) ↔ z≠j))
    (full : ∀ z,4*a<z → z<4*a+i → P z) (_miss : ¬P (4*a+i))
    (cap : ∀ z,P z → z<4*a+j ∨ (4*a+k+j<z ∧ z≤5*a) ∨ (5*a+2≤z ∧ z<5*a+i))
    (xp : pop P (4*a+1) (4*a+j)%2=1)
    (yp : pop P (4*a+k+j+1) (5*a+1)%2=1)
    (bp : pop P (5*a+2) (5*a+i)%2=0) : Loss a c off P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine Deck.play s (j:=j)
    ⟨f,by omega,(q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      fun _=>⟨(q 2 (by omega)).mpr (by omega),(q 3 (by omega)).mpr (by omega)⟩,
      fun g z l r=>full z l (by omega),fun g=>(q _ (by omega)).mp g rfl,
      fun z l r=>(q _ r).mpr (by omega),?_,full _ (by omega) (by omega),
      fun z h=>by have :=cap z h;omega,?_,?_⟩ (by omega) q ?_
  · unfold hs
    rw [popSingle (x:=j) (by omega) (by omega) (fun h=>(q _ (by omega)).mp h rfl)]
    intro z l r h;exact Classical.byContradiction fun b=>h ((q _ (by omega)).mpr b)
  · rw [Rim.popAdd _ (j:=4*a+j) (by omega) (by omega),
      pop0 (r:=4*a+n+1) (by intro z l r h;have :=cap _ h;omega)]
    omega
  · rw [Rim.popAdd _ (j:=4*a+k+j+1) (by omega) (by omega),
      pop0 (by intro z l r h;have :=cap _ h;omega)]
    omega
  rw [Rim.popAdd _ (j:=5*a+i) (by omega) (by omega),
    pop0 (r:=5*a+n) (by intro z l r h;have :=cap _ h;omega)]
  omega

#check gap
#print axioms gap
end
end Screen.DuoPass.Film
