import EdgeEndsPack
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure First (a c : Nat) (P : Board) : Prop extends Pack a c (2*a+2) P where
  h : edge a P=0 ∨ edge a P=2
  z : Z a c P%2=0
  form : Z a c P=0 ∨ AllLow a c P ∧ ∃ t, MinZ a c t P ∧ t%2=0

theorem First.toe0 (s : Size a c) (v : First a c P) : toe a P=0 := by
  rcases v.form with g|⟨_,_,mn,_⟩
  · exact clearZ s g
  exact mn.toe0

theorem repair (s : Size a c) (w : Strips a c) (v : Pack a c (2*a+2) P)
    (h : edge a P=0 ∨ edge a P=2) (k : toe a P=0) (z : Z a c P%2=1)
    (al : AllLow a c P) : Return a c (First a c) P := by
  have := s.width; have := s.offset; have := s.odd
  obtain ⟨t,mn⟩ := minExists s k z
  have l := mn.1; have r := mn.2.1; have p := mn.2.2.1
  by_cases e : t%2=0
  · by_cases f : Z a c P=1
    · have lz : Z a c (cut a c P t)+1=Z a c P := dPop (by omega) (by omega) r p
      have he := sameEdge (P:=P) (x:=t) s (by omega) (by unfold rim; omega)
      exact .inr ⟨_,p,.inl ⟨v.step s (by omega) (by omega) (by omega),by omega,by omega,.inl (by omega)⟩⟩
    have ex : ∃ y, a+2≤y ∧ y<a+c+1 ∧ P y ∧ y≠t := by
      apply Classical.byContradiction
      intro no
      exact f (popSingle (by omega) r p (fun y i j q => Classical.byContradiction
        fun g => no ⟨y,i,j,q,g⟩))
    obtain ⟨y,i,j,q,ne⟩ := ex
    have lz : Z a c (cut a c P y)+1=Z a c P := dPop (by omega) i j q
    have he := sameEdge (P:=P) (x:=y) s (by omega) (by unfold rim; omega)
    exact .inr ⟨_,q,.inl ⟨v.step s (by omega) (by omega) (by omega),by omega,by omega,
      .inr ⟨al.high s (by omega),t,preserveMin s mn (by omega) ne,e⟩⟩⟩
  exact takeEight s w v.shut v.toFloor v.zone mn h (by have := v.n; omega) v.o z (al.nonzero s)

theorem First.active (s : Size a c) (w : Strips a c) (v : First a c P) (o : O a c P≠0)
    (p : P x) : Return a c (First a c) (cut a c P x) := by
  have := s.width; have := s.offset
  have h := v.h; have z := v.z; have t' := v.toe0 s
  by_cases safe : mark a c (cut a c P x)
  · exact .inl safe
  have l := restrictX s v.toFloor v.n p safe
  have i := v.zone x p; unfold plain at i
  by_cases r : x<c+1
  · rcases v.form with g|⟨_,_,mn,e⟩
    · have m := mustZ s v.toFloor v.n l (by omega) p safe
      have b : Z a c (cut a c P x)=0 := voidCut g
      omega
    exact v.toRack.attackA s w (by omega) h mn e o l r p safe
  by_cases j : x<a+4-2*c
  · exact v.toRack.oPair s w (by omega) (.inr ⟨h,z,t'⟩) ⟨by omega,j⟩ p
  by_cases b : x<a
  · exact False.elim (safe (.inl (qLock s v.toFloor (by omega) b h)))
  by_cases k : x<a+2
  · have e := lessEdge s ⟨by omega,k⟩ p
    have z' : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
    exact (v.toRack.high s (x:=x) (by omega)).seven s w (by omega) (by omega)
      (by rw [sameToe s (by omega) (by omega)]; exact t') (by omega)
      (by rw [stayO s (by omega)]; exact o)
  by_cases q : x<a+c+1
  · have e := sameEdge (P:=P) (x:=x) s (by omega) (by unfold rim; omega)
    have z' : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) (by omega) q p
    have ne : a+2≠x := by intro eq; subst x; unfold toe at t'; rw [bit1 p] at t'; omega
    obtain g|⟨al,_⟩ := v.form
    · omega
    exact repair s w (v.toPack.step s (by omega) (by omega) (by omega)) (by omega)
      (by rw [sameToe s (by omega) ne]; exact t') (by omega) (al.high s (by omega))
  refine v.toPack.pair s (by omega) (by omega) (by omega) p ?_
  intro Q u eh _ ez same
  refine ⟨u,by omega,by omega,?_⟩
  rcases v.form with g|⟨al,t,mn,a'⟩
  · exact .inl (by omega)
  obtain ⟨l',r',p',m'⟩ := mn
  exact .inr ⟨fun z f => (same z (by omega)).mpr (al z f),t,
    ⟨l',r',(same t (by omega)).mpr p',fun z j k q => m' z j k ((same z (by omega)).mp q)⟩,a'⟩

theorem firstGood (s : Size a c) (w : Strips a c) (v : First a c P) : Good a c P := by
  have := s.width; have := s.offset
  by_cases o : O a c P=0
  · exact v.toRack.out s w (v.toRack.clearOfNoO s (by omega) o) (.inr ⟨v.h,v.z,v.toe0 s⟩)
  refine strategy (fun Q => First a c Q ∧ O a c Q≠0) ?_ (v.zone.sz s) ⟨v,o⟩
  intro Q u
  refine ⟨safeN s u.1.toFloor u.1.n,?_⟩
  intro x p
  rcases u.1.active s w u.2 p with h|⟨y,q,k|k⟩
  · exact .inl h
  · refine .inr ⟨_,q,?_⟩
    by_cases e : O a c (cut a c (cut a c Q x) y)=0
    · exact .inr (k.toRack.out s w (k.toRack.clearOfNoO s (by omega) e)
        (.inr ⟨k.h,k.z,k.toe0 s⟩))
    exact .inl ⟨k,e⟩
  exact .inr ⟨_,q,.inr k⟩

theorem fixFirst (s : Size a c) (w : Strips a c) (v : Pack a c (2*a+2) P)
    (h : edge a P=0 ∨ edge a P=2) (k : toe a P=0) (z : Z a c P%2=1)
    (al : AllLow a c P) : Return a c I P := by
  rcases repair s w v h k z al with h|⟨y,q,j|j⟩
  · exact .inl h
  · exact .inr ⟨_,q,.inr (firstGood s w j)⟩
  exact .inr ⟨_,q,.inr j⟩

#print axioms firstGood
#print axioms fixFirst
end
end EdgeEnds
