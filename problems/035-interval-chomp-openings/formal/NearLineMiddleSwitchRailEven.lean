import NearLineMiddleSwitchRailEarly
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Rise.mate (s : Size a c) (f : Rise a c h y r P)
    (d : i<r) (e : i%2=0) : EvenMate a c i P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  let U : Board := fun j => i≤j ∧ j<c-2 ∧ P (a+j) ∧ j%2=1
  let V : Board := fun j => j%2=0 ∧ P (a+j) ∧ (j<h ∨ y<j)
  have line : ∀ j,U j → (j<h ∨ y<j) → j<c-3 → V (j+1) := by
    rintro j ⟨g,b,p,o⟩ v w
    refine ⟨by omega,?_,by omega⟩
    rw [←Nat.add_assoc]
    by_cases m : j<h-2
    · exact (f.shift s _ (by omega) (by omega) (by omega)).mp p
    by_cases t : j=h-2
    · rw [show a+j+1=a+(h-1) by omega];exact f.guardB.2
    rw [Nat.add_assoc];exact f.endB _ (by omega) (by omega)
  have choose : ∀ j, ∃ b, U j → i≤b ∧ b<j ∧ b%2=0 ∧ P (a+b) ∧
      ((h<j ∧ j<y ∧ b=j-1) ∨ ((j<h ∨ y<j) ∧ V b ∧ ∀ z,b<z → z<j → ¬V z)) := by
    intro j
    by_cases u : U j
    · obtain ⟨g,b,p,o⟩:=u
      have n : j≠h := fun t=>f.gap (t ▸ p)
      by_cases q : h<j ∧ j<y
      · refine ⟨j-1,fun _=>⟨by omega,by omega,by omega,?_,.inl ⟨q.1,q.2,rfl⟩⟩⟩
        have k := f.mid (a+(j-1)) (by omega) (by omega) (by omega)
        rw [show a+(j-1)+1=a+j by omega] at k
        exact k.mpr p
      have jny : j≠y := fun t=>f.second (t ▸ p)
      have vi : V i := ⟨e,f.prefixB _ d,by omega⟩
      obtain ⟨w,b,l,v,m⟩:=Gap.popmax (show pop V i j≠0 from
        fun z=>popVoid z (by omega) (by omega) vi)
      exact ⟨w,fun _=>⟨b,l,v.1,v.2.1,.inr ⟨by omega,v,m⟩⟩⟩
    exact ⟨0,fun p=>False.elim (u p)⟩
  let m := fun j=>Classical.choose (choose j)
  have inj : ∀ j k,U j → U k → j<k → m j≠m k := by
    intro j k u v b eq
    have z : U j :=u
    obtain ⟨_,l,_,_,q⟩:= Classical.choose_spec (choose j) u
    obtain ⟨_,_,_,_,p⟩:= Classical.choose_spec (choose k) v
    change Classical.choose (choose j)=Classical.choose (choose k) at eq
    rcases q with ⟨_,_,_⟩|⟨q,⟨_,_,_⟩,_⟩ <;>
      rcases p with ⟨_,_,_⟩|⟨_,⟨_,_,_⟩,m⟩ <;> try omega
    obtain ⟨_,_,_,_⟩:=u
    obtain ⟨_,_,_,_⟩:=v
    exact m _ (by omega) (by omega) (line j z q (by omega))
  refine ⟨m,?_⟩
  intro j g b p o
  have z : U j:=⟨g,b,p,o⟩
  obtain ⟨b,l,t,q,_⟩:= Classical.choose_spec (choose j) z
  refine ⟨b,l,t,q,?_⟩
  intro k w v q t n
  have u : U k:=⟨w,v,q,t⟩
  rcases Nat.lt_trichotomy j k with a|a|a
  · exact False.elim (inj j k z u a n)
  · exact a
  exact False.elim (inj k j u z a n.symm)

#print axioms Rise.mate
theorem Rise.evenCMove (s : Size a c) (pl : ProtectedLaw a c) (f : Rise a c h y r P)
    (l : 0<i) (d : i<r) (e : i%2=0) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  let b := a+2*(c-1)
  have be : b=a+2*(c-1):=rfl
  have q := f.stock.high (z:=b) s (by omega) (by omega)
  have n : above a (duo a c P (2*a+i) b)+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := (f.counts s).2.1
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
    (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega))) ?_
  · have p := (f.lowC i (by omega)).mpr d
    have o : pop (duo a c P (2*a+i) b) (2*a) (2*a+r)+1=pop P (2*a) (2*a+r) :=
      popDrop (by omega) (by omega) p (fun z l v=>by
        rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
    rw [f.count s (by omega) (by omega)] at o
    unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro z j v p;have :=top _ p;omega)]
    omega
  obtain ⟨g,m⟩:=f.mate s d e
  refine ⟨g,?_⟩
  intro j l v p o
  obtain ⟨t,u,w,d,b⟩:=m j l v p.1.1 o
  exact ⟨t,u,w,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr d,fun k l v p=>b k l v p.1.1⟩

#print axioms Rise.evenCMove

end
end NearPass.Switch.Rails
