import DuoPassFilmLoop
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle


theorem first (s : Bounds a c k m) (g : GapLaw a c k m) (e:EdgeLaw a c k m)
    (d:HighLaw a c k m) (w:HomeLaw a c k m)
    (i j : Nat) (v : Screen.slot m i) (il : 4≤i) (jl : 6*a+i-m≤j) (ju : j<6*a-1) :
    Loss a c off (board a c i (j+1-5*a) 0 i (atPt j) nil) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=v.2.1
  let R:=board a c i (j+1-5*a) 0 i (atPt j) nil
  let t:=j-(5*a+k)
  have tj : j=5*a+k+t := by unfold t;omega
  have occ (z) (p : Physical.Board a c z) : R z ↔
      (z<5*a+i ∧ z≠4*a+i ∧ z≠4*a+k+(t+1)) ∨ z=j := by
    unfold R board atPt nil;simp only [p,true_and,or_false];omega
  have top (z) (p : R z) : z<5*a+i ∨ z=5*a+k+t := by
    unfold R board atPt nil at p;simp only [or_false] at p;omega
  have phys (z) (p:R z) : Physical.Board a c z := by
    by_cases b:2*a≤z
    · exact Opening.phys s b
    exact (p.resolve_right (by unfold nil atPt;simp only [or_false];omega)).2.1
  have ins (z) (l:2*a≤z) := occ z (Opening.phys s l)
  refine Field.loss (P:=R) (i:=i) (t:=t) s g e d w
    ⟨⟨frontRoom s.region (by omega) ⟨phys,?_,?_⟩,v.1,by omega,v.2.2,
      fun _ l u=>(ins _ (by omega)).mpr (by omega),?_,(ins _ (by omega)).mpr (by omega),
      fun _ l u=>(ins _ (by omega)).mpr (by omega),(ins _ (by omega)).mpr (by omega),?_,
      fun z p=>by have :=top z p;omega⟩,by omega,by omega,by omega,by omega,
      fun _ l u=>(ins _ (by omega)).mpr (by omega),?_,(ins _ (by omega)).mpr (by omega),
      (ins _ (by omega)).mpr (by omega),top,?_⟩
  · intro z b p;exact (occ z p).mpr (by omega)
  · intro y p x q d
    have :=(occ y (phys y p)).mp p
    rw [occ x q];unfold D at d;omega
  · rw [ins _ (by omega)];omega
  · intro r l u b;rw [ins _ (by omega),ins _ (by omega)];have :=v.2.2;omega
  · rw [ins _ (by omega)];omega
  have f:=popDrop (P:=fun _=>True) (Q:=R) (x:=4*a+i)
    (by omega : 4*a+1≤4*a+i) (by omega : 4*a+i<4*a+k+(t+1)) trivial
    (by intro z l u;rw [ins _ (by omega)];simp only [true_and];omega)
  have f' :=popDrop (P:=fun _=>True) (Q:=R) (x:=4*a+k+(t+1))
    (Nat.le_refl _) (by omega : 4*a+k+(t+1)<5*a) trivial
    (by intro z l u;rw [ins _ (by omega)];simp only [true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at f f'
  rw [Rim.popAdd _ (j:=4*a+k+(t+1)) (by omega) (by omega)]
  omega
#print axioms first
end
end Screen.DuoPass.Film
