import NearLineMiddleSwitchMate
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.evenCMove (s : Size a c) (pl : ProtectedLaw a c) (f : Third a c h y r P)
    (l : 0<i) (d : i<r) (e : i%2=0) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  let b := a+2*(c-1)
  have be : b=a+2*(c-1):=rfl
  have q := f.high.high (z:=b) s (by omega) (by omega)
  have n : above a (duo a c P (2*a+i) b)+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := (f.harness s).total s
  have top : ∀ z,duo a c P (2*a+i) b z → z<2*a+r := by
    intro z p
    have := f.roof z p.1.1;have g := p.2;unfold D at g
    by_cases w : z<2*a
    · omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC _ (by omega)).mp p.1.1;omega
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a+i) b)
  refine pl.even (r:=i) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by have :=top _ p;omega) l (by omega) e
    (fun j u=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC _ (by omega)).mpr (by omega)))
    (fun p=>p.1.2 (.inl rfl)) ?_ (by omega)
    (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega))) ?_
  · have p := (f.lowC i (by omega)).mpr d
    have o : pop (duo a c P (2*a+i) b) (2*a) (2*a+r)+1=pop P (2*a) (2*a+r) :=
      popDrop (by omega) (by omega) p (fun z l v=>by
        rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
    rw [f.toPacket.count s (by omega) (by omega)] at o
    unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro z j v p;have :=top _ p;omega)]
    omega
  obtain ⟨g,m⟩:=f.mate s d e
  refine ⟨g,?_⟩
  intro j l v p o
  obtain ⟨t,u,w,d,b⟩:=m j l v p.1.1 o
  exact ⟨t,u,w,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr d,fun k l v p=>b k l v p.1.1⟩

#print axioms Third.evenCMove
end
end NearPass.Switch
