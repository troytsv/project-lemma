import EdgeEndsEight
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure Toe (a c : Nat) (P : Board) : Prop where
  shut : Shut a c P
  deck : Deck a c P
  t : toe a P=1
  h : edge a P=0
  n : N c P%2=0
  o : O a c P%2=1
  z : Z a c P%2=1

theorem emptyToe (s : Size a c) (w : Strips a c) (v : Toe a c P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Toe a c) ?_ (v.deck.sz s) v
  intro Q b
  obtain ⟨u,d,t',h,n,o,z⟩ := b
  constructor
  · rintro (j|⟨_,_⟩)
    · exact j (d.quiet s)
    omega
  intro x p
  by_cases i : x≤2
  · exact lowTip s i p (by rw [d.sum]; omega)
  rcases d.rangeOK x p with e|⟨l,r⟩
  · by_cases j : x<c+1
    · obtain ⟨b',k,g,r',i'⟩ := cutA s d (by omega) j p
      by_cases y : Z a c (cut a c Q x)%2=0
      · exact .inl (.inr ⟨by rw [b'.sum]; omega,y⟩)
      obtain ⟨v,l,m,q⟩ := popPoint (show O a c (cut a c Q x) ≠ 0 by omega)
      obtain ⟨b'',e',a',h',z',t⟩ := cutO s b' ⟨l,m⟩ q
      exact .inr ⟨_,q,.inr (ground s ⟨b'',.two (by omega) (by omega) (by omega) (by omega) (by omega)⟩)⟩
    obtain ⟨b',k,g,r',i',m⟩ := cutO s d ⟨by omega,e⟩ p
    have py := onToe (m.trans t')
    obtain ⟨d',k',g',e',z',t⟩ := cutZ s b' ⟨by omega,by omega⟩ py
    rw [ite_eq_left rfl] at t
    exact .inr ⟨_,py,.inr (ground s ⟨d',.one (by omega) (by omega) (by omega) (by omega) (by omega)⟩)⟩
  by_cases j : x<a
  · exact .inl (.inl (pinQ s d.toFloor l j (.inr h)))
  by_cases k : x<a+2
  · have := lessEdge s ⟨by omega,k⟩ p; omega
  obtain ⟨b',n',g,r',i',q⟩ := cutZ s d ⟨by omega,r⟩ p
  split at q
  · exact onO s w (u.after s x) b' (by omega) q (by omega) (by omega) (by omega)
  obtain ⟨y,j',v,t⟩ := toeOther s (q.trans t') (by omega)
  obtain ⟨d',k',g',e',z',t''⟩ := cutZ s b' ⟨by omega,v⟩ t
  rw [ite_eq_right (by omega)] at t''
  exact .inr ⟨_,t,.inl ⟨(u.after s x).after s y,d',by omega,by omega,by omega,by omega,by omega⟩⟩

theorem minExists (s : Size a c) (t : toe a P=0) (z : Z a c P%2=1) : ∃ x, MinZ a c x P := by
  have := s.width
  obtain ⟨x,l,r,p,h⟩ := popMin (show Z a c P≠0 by omega)
  have ne : x≠a+2 := by intro eq; subst x; unfold toe at t; rw [bit1 p] at t; omega
  exact ⟨x,by omega,r,p,h⟩

#print axioms emptyToe
end
end EdgeEnds
