import DuoPassNestWave
import CrestPassDawnDown
import CrestPassDawnEven
import ZeroPassClose2
import ZeroPassLift
import CrestPassDawnLane
import CoastPassIslandFinal
import CoastPassXOrd
import CoastPassLagShape
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Nest
variable (s:Bounds a c k m) (v:Wave a c k m i P)
include s v

theorem Wave.debt: hs a P%2=1:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=v.il;have :=v.iu;have :=v.ie
  unfold hs
  rw [popSingle (x:=a) (by omega) (by omega) (by
    unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact v.a0)]
  intro z l u h;apply Classical.byContradiction;intro e
  exact h (v.f.haveAt _ (by omega) (by omega))

theorem Wave.start: ¬goodAt a c off P (3*a+1):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=v.il;have :=v.iu;have :=v.ie
  rintro ⟨q,d⟩
  let R:=cut a c P (3*a+1)
  have f:Room a c (3*a) R:=⟨v.f.toReady.keep s.toSize (by omega),
    fun z l r=>⟨v.f.haveAt _ l (by omega),by unfold D;omega⟩⟩
  have b (z) (l:2≤z) (u:z<a):R (3*a+z):=⟨v.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  refine (Interval.recursion.mp d).2 ⟨_,Dawn.down s f
    ⟨v.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩ (fun g=>g.2 (.inl rfl))
    (iff_of_true (b _ (by omega) (by omega)) (b _ (by omega) (by omega)))
    (fun z l u=>b z (by omega) (by omega)) (b _ (by omega) (by omega)) ?_⟩
  intro z g l;have :z≠4*a:=fun e=>v.a0 (e ▸ g.1);have :=g.2;unfold D at this;omega

theorem Wave.lowerPair (l:3≤j) (u:j≤m)
    (p:pop P (4*a+k+j+1) (5*a)%2=1 ∧ 4≤j ∨
       pop P (4*a+k+j+1) (5*a)%2=0 ∧ j=3):
    Answer a c P (3*a+j) (3*a+2):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=v.il;have :=v.iu;have :=v.ie
  let T:=duo a c P (3*a+j) (3*a+2)
  have f:Room a c (3*a) P:=⟨v.f.toReady,fun z l r=>v.f.haveAt _ l (by omega)⟩
  have q (z) (r:z<a):T (3*a+z) ↔ z≠2 ∧ z≠j:=by
    unfold T duo cut D;rw [and_iff_right (v.f.haveAt _ (by omega) (by omega))];omega
  have debt:hs a T%2=1:=by
    have d:=v.debt s
    have qj:=v.f.haveAt (3*a+j) (by omega) (by omega)
    have h:cut a c P (3*a+j) (3*a+2):=⟨v.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
    unfold hs T duo;unfold hs at d
    rw [←Narrow.toggle (by omega) (by omega) h c,←Narrow.toggle (by omega) (by omega) qj c];omega
  have rail:Rail a c k T:=by
    refine ⟨kept s.toSize f (by omega) (by omega),
      (q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
      ⟨⟨v.head _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro z g r;have :=v.cap _ g.1.1;have :z≠4*a:=fun e=>v.a0 (e ▸ g.1.1)
    have :=g.2;unfold D at this;omega
  refine v.f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  have tail:ys a k T=pop P (4*a+k+j+1) (5*a):=Dawn.laneTail s (by omega) (by omega) u P
  rcases p with ⟨e,b⟩|⟨e,rfl⟩
  · exact Dawn.lane2 s (evenTop s) (closeBoth s).1 ⟨rail,fun t _ v=>q _ v,debt⟩ b u (by rw [tail,e])
  exact Dawn.even23 s (evenTop s) (closeBoth s).1 rail debt
    (fun z l r=>(q _ (by omega)).mpr (by omega))
    (fun g=>((q _ (by omega)).mp g).1 rfl) (fun g=>((q _ (by omega)).mp g).2 rfl)
    (fun z l r=>(q _ (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega)) (by rw [tail,e])

#print axioms Wave.lowerPair
#print axioms Wave.start
end Nest
end
end Screen.DuoPass.Film
