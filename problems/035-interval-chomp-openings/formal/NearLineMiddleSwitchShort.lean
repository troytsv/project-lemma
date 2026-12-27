import NearLineMiddleSwitchFar
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.short (s : Size a c) (pl : ProtectedLaw a c) (f : Third a c h y r P)
    (full : ∀ i,c-3≤i → i<a → P (a+i)) (v : r<h) (l : y<t) (g : t<c-3) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  let z:=a+(k a c+t)
  have ez : z=a+(k a c+t):=rfl
  have p : P z := full _ (by omega) (by omega)
  have q := full (k a c) (by omega) (by omega)
  have e : above a (duo a c P z (a+k a c))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := (f.harness s).total s
  have d : ∀ x, duo a c P z (a+k a c) x → x<2*a+r := by
    intro x p
    have := f.roof x p.1.1;have := p.2; unfold D at this
    by_cases b : x<2*a
    · omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    have :=(f.lowC _ (by omega)).mp p.1.1;omega
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P z (a+k a c))
  refine pl.odd (r:=r) (duoFrame f.toFrame (by omega) (by omega))
    (fun x p=>by have := d _ p;omega) f.pos (by omega) f.parity
    (fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC _ (by omega)).mpr v))
    (fun p => Nat.lt_irrefl _ (d _ p)) ?_ (by omega) ?_
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega)))
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega))) ?_
  · unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro x l r p;have :=d _ p;omega),
      popEq (Q:=P) (fun x j w=>(duoSame (by omega) (by omega) (by omega) (by omega))),f.toPacket.count s (by omega) (by omega)]
    omega
  · unfold U;rw [popEq (Q:=P) (fun x j v=>(duoSame (by omega) (by omega) (by omega) (by omega)))]
    exact (f.harness s).low s
  intro i b u w m
  by_cases j : h-2<i
  · exact False.elim (m _ (by omega) j ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1))
  by_cases o : i%2=1
  · exact o
  have k := f.start (a+(i-1)) (by omega) (by omega) (by omega)
  rw [show a+(i-1)+1=a+i by omega] at k
  exact False.elim (m _ (by omega) (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (k.mpr w.1.1)))

#print axioms Third.short
end
end NearPass.Switch
