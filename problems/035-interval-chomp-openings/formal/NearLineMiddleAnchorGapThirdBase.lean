import NearLineMiddleAnchorGapHandle
import NearLineMiddleSwitchThirdSpec
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem thirdCount (s : Size a c) (f : Switch.Third a c h y r P) :
    U a P (c-2)%2=0 ∧ above a P%2=1 ∧ ∃ w,h<w ∧ w≤y ∧ w%2=1 ∧ U a P w%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.parity;have := f.before
  have b : pairs P (a+1) (a+h) := by
    intro z l v u
    by_cases k : z<a+r
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [Nat.add_assoc];exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))
    by_cases t : z<a+(h-2)
    · exact f.start _ (by omega) t (by omega)
    rw [show z=a+(h-2) by omega,show a+(h-2)+1=a+(h-1) by omega]
    exact iff_of_true f.guardB.1 f.guardB.2
  have mid : pairs P (a+(h+1)) (a+y) := by
    intro z l v t
    by_cases j : z<a+(y-2)
    · exact f.mid _ l j t
    rw [show z=a+(y-2) by omega,show a+(y-2)+1=a+(y-1) by omega]
    exact iff_of_true f.pre.1 f.pre.2
  have g : pop P a (a+(h+1))%2=1 := by
    have m := oddFrom (show P a from f.prefixB 0 (by omega)) (by omega) b (by omega)
    rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+h by omega),bit0 f.first];omega
  have t : pop P a (a+(c-3))%2=1 := by
    have n := mid.even (by omega);have m := f.endB.even (by omega)
    have z : pop P (a+(h+1)) (a+(y+1)) = pop P (a+(h+1)) (a+y) := by
      rw [show a+(y+1)=a+y+1 by omega,pop,ite_eq_left (show a+(h+1)≤a+y by omega),bit0 f.second,Nat.add_zero]
    rw [Gap.add _ (j:=a+(h+1)) (by omega) (by omega),
      Gap.add _ (l:=a+(h+1)) (j:=a+(y+1)) (by omega) (by omega),
      z];omega
  refine ⟨?_,?_,?_⟩
  · unfold U;rw [show a+(c-2)=a+(c-3)+1 by omega,pop,ite_eq_left (show a≤a+(c-3) by omega),
      bit1 (f.high.edge s)];omega
  · have := f.high.even s;unfold above;rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega)];omega
  obtain ⟨i,l,v,q,m⟩:=popMin (show pop P (a+(h+1)) (a+y)≠0 from fun e=>popVoid e (by omega) (by omega) f.pre.1)
  have p : i%2=a%2 := by
    by_cases d : i%2=a%2
    · exact d
    have t := mid (i-1) (by omega) (by omega) (by omega)
    rw [show i-1+1=i by omega] at t
    exact False.elim (m _ (by omega) (by omega) (t.mpr q))
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤i by omega)
  refine ⟨j+1,by omega,by omega,by omega,?_⟩
  unfold U;rw [← Nat.add_assoc,pop,ite_eq_left (show a≤a+j by omega),bit1 q,
    Gap.add _ (j:=a+(h+1)) (by omega) (by omega),pop0 m];omega

theorem thirdLast (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (n : Node a c l v P) (gap : ∀ i,i<c-2 → (P (2*a+i) ↔ i<r ∧ i≠l))
    (u : l<r) (t : r%2=1) (s' : r<c-3) (start : l<w) (up : w≤c-2)
    (low : U a P w%2=0) (high : H a c P w%2=0) (hole : w=l+1 ∨ r<w) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := n.odd
  apply returnArc s ll hl tl ol n.toFrame n.roof n.odd n.top start up n.eb (n.last s)
    (fun i u=>n.row i (.inl u)) low high ((gap (l+1) (by omega)).mpr (by omega))
    (by omega) (by omega) n.c0 n.front (by omega) n.hole (.inl rfl)
  · rcases hole with z|z
    · exact .inl z.symm
    exact .inr (.inr (.inr (fun p=>by have := ((gap _ (by omega)).mp p).1;omega)))
  refine ⟨2*a+r,by omega,by omega,by omega,?_,fun p=>by have := (gap r (by omega)).mp p.1.1;omega,?_⟩
  · intro i b u t;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,gap _ (by omega),gap _ (by omega)];omega
  rw [Nat.add_assoc]
  intro i b u o;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega)]
  by_cases j : i<2*a+(c-2)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,gap _ (by omega),gap _ (by omega)];omega
  exact n.extra _ (by omega) u (by omega)
end
end NearPass.Anchor.Gap
