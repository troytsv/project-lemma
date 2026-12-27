import EdgeEndsSecondA
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem secondGood (s : Size a c) (w : Strips a c) (v : Second a c m P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Second a c m) ?_ (v.zone.sz s) v
  intro Q u
  have n := u.n; have o := u.o; have z := u.z; have h := u.h; have b := u.bound
  refine ⟨safeN s u.toFloor n,?_⟩
  intro x p
  by_cases safe : mark a c (cut a c Q x)
  · exact .inl safe
  have l := restrictX s u.toFloor n p safe
  have i := u.zone x p; unfold plain at i
  by_cases r : x<c+1
  · exact u.ordinary s w l r p safe
  by_cases j : x<a+4-2*c
  · exact u.toRack.oPair s w b (.inl ⟨h,z⟩) ⟨by omega,j⟩ p
  by_cases k : x<a
  · rcases bit01 Q (a+2) with t|t
    · refine replyQ s w u.shut u.toFloor h t n o z (u.al _ (by omega)) (by omega) k p safe ?_
      intro y v; have m := u.zone _ v.1.1; have d := v.2; unfold D at d; unfold plain at m ⊢; omega
    exact False.elim (safe (.inl (pinQ s u.toFloor (by omega) k (.inl t))))
  have g := u.toRack.high (x:=x) s (by omega)
  have al := u.al.high (x:=x) s (by omega)
  by_cases ne : x<a+2
  · have e := lessEdge s ⟨by omega,ne⟩ p
    have t := sameToe (x:=x) (P:=Q) s (by omega) (by omega)
    have e' : Z a c (cut a c Q x)=Z a c Q := cPop (by omega) (by omega)
    rcases bit01 Q (a+2) with t'|t'
    · have m' := u.short t'
      have pack := u.toPack.step s (x:=x) (by omega) (by omega) (by omega)
      refine fixFirst s w ⟨⟨g.toFloor,g.shut,g.zone.enlarge b,g.n,g.o⟩,?_⟩ (by omega)
        (t.trans t') (by omega) al
      have em := pack.even
      by_cases l' : a+c+2≤m
      · have me : pop (cut a c Q x) m (2*a+2)=0 := by
          apply pop0; intro y j _ q
          have d := g.zone _ q; unfold plain at d; omega
        rw [popAdd _ l' b,me,Nat.add_zero]; exact em
      rw [pop0 (by intro y j _ q; have d := g.zone _ q; unfold plain at d; omega)]
    have t1 : toe a Q=1 := t'
    refine takeO s g.shut g.toFloor (g.zone.enlarge b) (al.nonzero s) ?_
    intro T u' d n' o' e'' t'' z'
    exact emptyToe s w ⟨u',d,by omega,by omega,by have := g.n; omega,by have := g.o; omega,by omega⟩
  by_cases zz : x<a+c+1
  · have e := sameEdge (P:=Q) (x:=x) s (by omega) (by unfold rim; omega)
    have z' : Z a c (cut a c Q x)+1=Z a c Q := dPop (by omega) (by omega) zz p
    rcases bit01 (cut a c Q x) (a+2) with t|t
    · exact g.seven s w b (by omega) t (by omega) (al.nonzero s)
    obtain ⟨y,i',j',q⟩ := toeOther s t (by omega)
    have z'' : Z a c (cut a c (cut a c Q x) y)+1=Z a c (cut a c Q x) :=
      dPop (by omega) (by omega) j' q
    have e' := sameEdge (P:=cut a c Q x) (x:=y) s (by omega) (by unfold rim; omega)
    have t' := sameToe (P:=cut a c Q x) (x:=y) s (by omega) (by omega)
    have j'' : toe a (cut a c Q x)=1 := t
    exact .inr ⟨_,q,.inl ⟨(u.toPack.step s (by omega) (by omega) (by omega)).step s
      (by omega) (by omega) (by omega),al.high s (by omega),by omega,by omega,b,by omega⟩⟩
  refine u.toPack.pair s b (by omega) (by omega) p ?_
  intro T g' e t z' f
  exact ⟨g',fun y k => (f y (by omega)).mpr (u.al y k),by omega,by omega,b,
    fun m' => u.short (by omega)⟩

#print axioms secondGood
end
end EdgeEnds
