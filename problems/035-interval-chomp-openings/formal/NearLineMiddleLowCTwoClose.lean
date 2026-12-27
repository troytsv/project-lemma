import NearLineMiddleLowCTwo
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Two.only (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Two a c x P) (l : 3≤i) (r : i<x) (p : P (a+i))
    (unique : ∀ j, a+3≤j → j<a+(c-2) → P j → j=a+i) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.hi
  let Q := duo a c P (a+i) a
  have n (y : Nat) (b : 3≤y) (e : y≤c-2) : U a Q y=2 := by
    unfold U
    rw [Gap.add _ (j:=a+1) (by omega) (by omega),Gap.add _ (l:=a+1) (j:=a+3) (by omega) (by omega),
      pop0 (l:=a) (r:=a+1) (by intro z v w q; exact q.2 (.inl (by omega))),
      popfull (l:=a+1) (r:=a+3) (by
        intro z v w
        exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.full _ (by omega) w)),
      pop0 (l:=a+3) (by
        intro z v w q; exact q.1.2 (.inl (unique z v (by omega) q.1.1).symm))]
    omega
  apply clearB s hh u.twin u.even (by omega) (by omega) p
  apply quietAfter s ll hl u.twin u.b2 (by omega)
  · intro y b e o
    by_cases j : 3≤y
    · rw [show U a _ y=2 from n _ j (by omega)] at o; omega
    rw [show y=2 by omega, show H a c Q 2=H a c P 2 from
      popEq (by intro z v w;unfold k at v;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.hh
  intro _ _ h
  have v := h.shortOdd; rw [show U a _ (c-2)=2 from n _ (by omega) (by omega)] at v; omega

theorem Two.update (s : Size a c) (u : Two a c x P)
    (l : 3≤i) (r : i<x) (p : P (a+i)) (b : a+x≤z) (e : z<a+(c-2))
    (q : P z) (only : ∀ j, a+3≤j → j<z → P j → j=a+i) :
    Answer a c (Twice a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.hi; have := u.le
  have ge : a+(c-2)<a+k a c+2 := by unfold k; omega
  have bound : a+k a c+2<2*a-1 := by unfold k; omega
  have d : pop P a (z+1)=5 := by
    rw [Gap.add _ (j:=a+3) (by omega) (by omega),
      Gap.add _ (l:=a+3) (j:=z) (by omega) (by omega),
      popfull u.full,popSingle (l:=a+3) (r:=z) (by omega) (by omega) p only,
      popSingle (l:=z) (by omega) (by omega) q (by intro t j l' _; omega)]
    omega
  have g : pop P (z+1) (a+k a c+2) ≠ 0 := by
    have n := u.even; have t := u.hh
    unfold above at n; unfold H at t
    rw [Gap.add _ (j:=z+1) (by omega) (by omega),
      Gap.add _ (l:=z+1) (j:=a+k a c+2) (by omega) (by omega)] at n
    omega
  obtain ⟨y,v,w,py⟩ := popPoint g
  have py' : P (a+(y-a)) := by rwa [Nat.add_sub_of_le (by omega : a≤y)]
  obtain ⟨tv,nv⟩ := twinPair s (by omega) u.twin u.even (by omega) (by omega)
    (by omega) (by omega) (by omega) p py'
  have lv : duo a c P (a+i) (a+(y-a)) (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last
  refine returnB s py' (by omega) (by omega) (by omega)
    ⟨z+1-a,tv,nv,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b2,lv,
     ?_,by omega,by omega,?_,?_⟩
  · rw [show H a c (duo a c P (a+i) (a+(y-a))) 2=H a c P 2 from
      popEq (fun _ b w => duoSame (by omega) (by omega) (by omega) (by omega)),u.hh]
  · apply popSingle (by unfold k; omega) (by omega) lv
    intro t j h pi
    exact oneAt pi.1.1 (l:=a+k a c+x) (r:=2*a) (by omega) h (by unfold k; omega) (by omega)
      u.guard u.last
  unfold U duo
  rw [show a+(z+1-a)=z+1 by omega,cPop (by omega) (by omega)]
  have := dPop (a:=a) (c:=c) (l:=a) (r:=z+1) (by omega) (by omega) (by omega) p
  omega

theorem Two.lower (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Two a c x P) (l : 3≤i) (r : i<x) (p : P (a+i)) :
    Answer a c (Twice a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.hi
  by_cases v : ∃ j, a+3≤j ∧ j<a+x ∧ P j ∧ j≠a+i
  · obtain ⟨j,m,n,q,d⟩ := v
    have t : P (a+(j-a)) := by rwa [Nat.add_sub_of_le (by omega : a≤j)]
    exact u.recur s l (by omega) p (by omega) (by omega) t (by omega) (.inl (by omega))
      (.inl (by unfold k; omega))
  by_cases t : pop P (a+x) (a+(c-2))=0
  · left; apply u.only s ll hl hh l r p
    intro j m n q
    by_cases d : j<a+x
    · exact Classical.byContradiction (fun k => v ⟨_,m,d,q,k⟩)
    exact False.elim (popVoid t (by omega) n q)
  obtain ⟨z,b,e,q,mn⟩ := popMin t
  apply u.update s l r p b e q
  intro j m n q
  by_cases d : j<a+x
  · exact Classical.byContradiction (fun k => v ⟨_,m,d,q,k⟩)
  exact False.elim (mn j (by omega) n q)

theorem twoLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (t : Two a c x P) : Loss a c off P := by
  have := s.width; have := s.offset
  apply inductionOnBoard _ _ (show Twice a c P from ⟨x,t⟩)
  rintro Q ⟨v,u⟩
  have b := twinBound s (by omega) u.twin
  refine ⟨fun _ p => by have := b _ p; omega,u.free s ll hl,?_⟩
  intro z l p
  by_cases j : 2*a≤z
  · exact .inl (twinHigh s hh (by omega) (by omega) u.twin u.even j p)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have := u.hi; have := u.le
  by_cases g : i=0
  · subst i; exact .inl (pure0 s hh u.twin.1 b u.even p)
  by_cases h : i=1
  · subst i
    exact .inl (clearB s hh u.twin u.even (by omega) (by omega) p (minTwo s ll hl u.twin u.b2))
  by_cases d : i=2
  · subst i
    left; apply hitLow s ll u.twin.1 u.start (by omega) u.guard u.last (by omega)
      p u.twin.2.2.1 u.twin.2.2.2.1
    right
    rw [show T a Q 2=1 from popSingle (by omega) (by omega) u.twin.2.2.2.1 (by
      intro i v r pi;have := u.twin.2.2.2.2.2 i pi v; omega)]
  by_cases d : i=a-1
  · left
    apply lastTwo s ll hl hh (twinDrop s (by omega) u.twin (by omega) (by omega))
    · have := u.even
      have w : above a (cut a c Q (a+i))+1=above a Q := dPop (by omega) (by omega) (by omega) p
      omega
    exact fun t => t.2 (.inl (by omega))
  by_cases k' : i<v
  · exact u.lower s ll hl hh (by omega) k' p
  exact u.upper s ll hl hh (by omega) (by omega) p

#print axioms twoLaw

end
end NearPass.LowC
