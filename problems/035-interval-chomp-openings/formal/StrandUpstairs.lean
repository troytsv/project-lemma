import StrandCradleTip

namespace Interval.Strand
noncomputable section
variable {a c x : Nat} {P : Board}

theorem Cradle.loss (s : Size a c) (v : Cradle a c P) : Loss a c (mark a) P := by
  have :=s.line;have :=s.bound;have :=s.even
  refine sustained P (Cradle a c) _ (3*a) ?_ v
  intro Q g
  have k:=g.stock
  have t : Q (a-1) := k _ (by unfold baseRing;omega)
  have b : Q a := k _ (by unfold baseRing;omega)
  have small := fun z (l : z≤c) => k z (.inl l)
  refine ⟨?_,?_,?_⟩
  · intro z p;have :=g.zone _ p;unfold baseRing midRing capRing at this;omega
  · rintro (⟨h,_⟩|⟨_,⟨h,_⟩|⟨_,e,_⟩⟩)
    · exact h (small _ (by omega))
    · exact h t
    exact e (iff_of_true t b)
  intro x p
  by_cases f : x=0
  · subst x;exact .inl (quitZero s t)
  right
  rcases g.zone _ p with q|q|q
  · rcases q with q | h | h | ⟨l,r⟩ | ⟨l,r⟩
    · by_cases one : x=1
      · subst x;exact ⟨2,⟨small _ (by omega),by unfold D;omega⟩,.inr (g.twin s)⟩
      by_cases two : x=2
      · subst x;refine ⟨1,⟨small _ (by omega),by unfold D;omega⟩,.inr ?_⟩
        rw [swapped];exact g.twin s
      by_cases y : x=c-1 ∧ Q (a+c-2)
      · obtain ⟨rfl,u⟩ := y
        exact ⟨a,⟨b,by unfold D;omega⟩,.inr (g.before s u)⟩
      refine ⟨a-1,⟨t,by unfold D;omega⟩,.inr ?_⟩
      by_cases h : c-1≤x
      · by_cases z : x=c
        · exact g.outside s (.inl z)
        have d : x=c-1 := by omega
        exact g.outside s (.inr ⟨d,fun u => y ⟨d,u⟩⟩)
      by_cases even : x%2=0
      · exact g.even s (by omega) (by omega) even
      exact g.odd s ⟨s,by omega,by omega,by omega⟩
    · subst x;exact ⟨0,⟨small _ (by omega),by unfold D;omega⟩,.inr (g.tip s)⟩
    · subst x;refine ⟨3,⟨small _ (by omega),by unfold D;omega⟩,.inr ?_⟩
      rw [swapped];exact g.first s
    · by_cases u : x=a+2
      · subst x;refine ⟨c,⟨small _ (by omega),by unfold D;omega⟩,.inr ?_⟩
        rw [swapped];exact g.grid s
      exact ⟨c-2,⟨small _ (by omega),by unfold D;omega⟩,.inr (g.pocket s (by omega) r)⟩
    exact ⟨2,⟨small _ (by omega),by unfold D;omega⟩,.inr (g.endBit s l r)⟩
  · unfold midRing at q
    obtain ⟨z,m,e⟩ := closeBand q (by omega)
    have h:=g.paired z m
    rcases e with rfl|rfl
    · exact ⟨x+1,⟨h.mp p,by unfold D;omega⟩,.inl (g.rib s m)⟩
    refine ⟨z,⟨h.mpr p,by unfold D;omega⟩,.inl ?_⟩
    rw [swapped];exact g.rib s m
  obtain ⟨y,l,r,qy,d⟩ := popOther q.1 q.2 p g.high
  unfold capRing at q
  exact ⟨y,⟨qy,by unfold D;omega⟩,.inl (g.top s p qy q ⟨l,r⟩ (Ne.symm d))⟩

theorem lastReply (s : Size a c) :
    goodAt a c (mark a) (cut a c (field a c) (2*a)) (a+1) := by
  have :=s.bound;have :=s.line
  exact ⟨⟨.inr (by omega),by unfold D;omega⟩,(Cradle.start s).loss s⟩

theorem upstairs (s : Size a c) (x : Nat) :
    goodAt a c (mark a) (field a c) x ↔ (3≤x ∧ x+3≤c ∧ x%2=1) := by
  constructor
  · intro h
    rcases narrow s h with p|rfl
    · exact ⟨p.left,p.right,p.odd⟩
    exact False.elim ((recursion.mp h.2).2 ⟨_,lastReply s⟩)
  rintro ⟨l,r,k⟩
  exact Center.strategy ⟨s,l,r,k⟩
#print axioms Cradle.loss
#print axioms lastReply
#print axioms upstairs
end
end Interval.Strand
