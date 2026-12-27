import NearLineMiddlePassBurst
namespace NearPass.Fold
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Anchor Hall

theorem oddTail (s : Size a c) (f : Frame a c P) (b : ∀ z, a≤z → z<2*a → P z)
    (c0 : P (2*a)) (c1 : P (2*a+1)) (l : 2≤t) (r : t≤k a c)
    (o : T a (cut a c P (a+t)) a%2=1) : ¬goodAt a c off P (a+t) := by
  have := s.width;have := s.offset;have := s.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+t) (2*a)
  have p := survives (a:=a) (c:=c) (x:=a+t) c0 (by omega) (by omega)
  have g : Rows a c Q := by
    refine ⟨duoFrame f (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (b _ (by omega) (by omega)),
      fun h=>h.2 (.inl rfl)⟩
    intro z q;have := q.1.2;have := q.2;unfold D at *;omega
  have e : above a Q%2=0 := by
    have n := dPop (a:=a) (c:=c) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) (b (a+t) (by omega) (by omega))
    rw [popfull b] at n
    unfold above Q duo;rw [cPop (by omega) (by omega)];omega
  have w : T a Q a+1=T a (cut a c P (a+t)) a := dPop (by omega) (by omega) (by omega) p
  refine refute (y:=2*a) ⟨p,(Table.double s g).mpr (Two.oddMin e (by omega) (b:=1) ?_ rfl)⟩
  refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr c1⟩,?_⟩
  intro j q;exact Nat.le_of_not_gt (fun e=>g.gap (by have := q.2; rwa [show j=0 by omega] at this))

theorem tally (s : Size a c) (l : t≤k a c) (near : ∀ z, 2*a≤z → z<2*a+t → P z) :
    T a (cut a c P (a+t)) a=t+Anchor.far a c (cut a c P (a+t)) := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  unfold T Anchor.far
  rw [show 2*a+a=3*a by omega,Gap.add _ (j:=2*a+k a c) (by omega) (by omega),
    Gap.add _ (j:=2*a+t) (by omega) (by omega), popfull (r:=2*a+t)
      (fun _ i j=>survives (near _ i j) (by omega) (by omega)),
    pop0 (l:=2*a+t) (by intro z b d p;have := p.2;unfold D at this;omega)]
  omega

#print axioms oddTail

end
end NearPass.Fold
