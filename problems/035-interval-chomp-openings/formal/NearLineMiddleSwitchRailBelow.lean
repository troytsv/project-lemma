import NearLineMiddleSwitchRailLeave
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem Flat.belowK (s : Size a c) (f : Flat a c y r P)
    (l : a+(c-2)≤i) (v : i<a+k a c) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  obtain ⟨j,b,d,w⟩ : ∃ j, a+2*(c-1)≤j ∧ j≤a+2*(c-1)+1 ∧ j≠i := by
    by_cases e : i=a+2*(c-1)
    · exact ⟨a+2*(c-1)+1,by omega,by omega,by omega⟩
    exact ⟨a+2*(c-1),by omega,by omega,by omega⟩
  have q := f.stock.high s b (by omega)
  have n : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := (f.counts s).2
  have bound : ∀ z,duo a c P i j z → z<2*a+r := by
    intro z m
    by_cases t : z<2*a
    · omega
    have :=f.roof _ m.1.1;have g :=m.2;unfold D at g
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have :=(f.lowC _ (by omega)).mp m.1.1;omega
  have near : ∀ u,u<r → duo a c P i j (2*a+u) :=
    fun u e=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC _ (by omega)).mpr e)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P i j)
  apply (Table.prot s).even (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by have := bound z p;omega) (by omega) (by omega) f.evenR near
    (fun p=>by have :=bound _ p;omega) _ (by omega)
    (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega)))
  · refine ⟨fun t=>t-1,?_⟩
    intro t h u p o;dsimp only
    refine ⟨by omega,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ?_,by intros;omega⟩
    have d : t≠y := fun e=>f.second (e ▸ p.1.1)
    by_cases c' : t<y
    · have b:= f.aligned (a+(t-1)) (by omega) (by omega) (by omega)
      rw [show a+(t-1)+1=a+t by omega] at b;exact b.mpr p.1.1
    exact f.endB _ (by omega) (by omega)
  unfold T
  rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
    popfull (by intro z b v;obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le b;exact near _ (by omega)),
    pop0 (l:=2*a+r) (by intro z b v p;have :=bound z p;omega)]
  omega
#print axioms Flat.belowK
end
end NearPass.Switch.Rails
