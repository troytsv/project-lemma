import EdgeEndsSeven
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem maskNormal (s : Size a c) (f : Floor a c P) (h : edge a P=1) (t : toe a P=0) :
    normal (back a P) := by
  unfold edge at h
  rw [f.mask s,t]
  right; omega

theorem fallback (s : Size a c) (w : Strips a c) (u : Shut a c P) (d : Deck a c P)
    (h : edge a P=0 ∨ edge a P=2) (t : toe a P=0) (n : N c P%2=0)
    (o : O a c P%2=0) (z : Z a c P%2=0) : Good a c P := by
  rcases h with h|h
  · exact ground s ⟨d,.one n o h z t⟩
  exact w.five u d n o h z

theorem onO (s : Size a c) (w : Strips a c) (u : Shut a c P) (d : Deck a c P)
    (h : edge a P=0 ∨ edge a P=2) (t : toe a P=0) (n : N c P%2=0)
    (o : O a c P%2=1) (z : Z a c P%2=0) : Return a c I P := by
  obtain ⟨y,l,r,p⟩ := popPoint (show O a c P ≠ 0 by omega)
  obtain ⟨d',k,m,g,e,i⟩ := cutO s d ⟨l,r⟩ p
  exact .inr ⟨_,p,.inr (fallback s w (u.after s y) d' (by omega) (by omega)
    (by omega) (by omega) (by omega))⟩

theorem backOut (s : Size a c) (w : Strips a c) (u : Shut a c P) (d : Deck a c P)
    (h : edge a P+1=2 ∧ O a c P%2=1 ∨ (edge a P=0 ∨ edge a P=2) ∧ O a c P%2=0)
    (t : toe a P=0) (n : N c P%2=0) (z : Z a c P%2=0) : Good a c P := by
  rcases h with ⟨k,o⟩|⟨k,o⟩
  · exact seven s w ⟨u,d.rangeOK,(front7 _).mpr d.three,n,o,.inl ⟨maskNormal s d.toFloor (by omega) t,z⟩⟩
  exact fallback s w u d k t n o z

theorem MinZ.toe0 (v : MinZ a c t P) : toe a P=0 :=
  bit0 (v.2.2.2 _ (Nat.le_refl _) v.1)

theorem minExit (s : Size a c) (w : Strips a c) (u : Shut a c P) (d : Deck a c P)
    (h : edge a P+1=2 ∧ O a c P%2=1 ∨ (edge a P=0 ∨ edge a P=2) ∧ O a c P%2=0)
    (v : MinZ a c t P) (z : Z a c P%2=1) : Return a c I P := by
  have := s.width; have := s.offset
  have t0 := v.toe0
  by_cases n : N c P%2=0
  · obtain ⟨l,r,p,_⟩ := v
    obtain ⟨b,k,m,g,e,i⟩ := cutZ s d ⟨by omega,r⟩ p
    rw [ite_eq_right (by omega)] at i
    exact .inr ⟨_,p,.inr (backOut s w (u.after s t) b (by omega) (by omega) (by omega) (by omega))⟩
  obtain ⟨p,l,r,q⟩ := v.lower s d.toFloor
  obtain ⟨b,k,m,g,i⟩ := cutA s d l r p
  exact .inr ⟨_,p,.inr (backOut s w (u.after s _) b (by omega) (by omega) (by omega) (by rw [q]))⟩

structure Eight (a c t : Nat) (P : Board) : Prop where
  shut : Shut a c P
  deck : Deck a c P
  mn : MinZ a c t P
  edge02 : edge a P=0 ∨ edge a P=2
  n : N c P%2=(t-a-2)%2
  o : O a c P%2=1
  z : Z a c P%2=1

theorem eightA (s : Size a c) (w : Strips a c) (v : Eight a c t P)
    (l : 3≤x) (r : x<c+1) (p : P x) : Return a c (Eight a c t) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨u,d,m,h,n,o,z⟩ := v
  have et := m.toe0
  obtain ⟨b,k,g,e,i⟩ := cutA s d l r p
  by_cases c0 : Z a c (cut a c P x)%2=0
  · by_cases n0 : N c (cut a c P x)%2=0
    · exact onO s w (u.after s x) b (by omega) (by omega) n0 (by omega) c0
    exact .inl (.inr ⟨by rw [b.sum]; omega,c0⟩)
  obtain ⟨y,j,j',q⟩ := popPoint (show Z a c (cut a c P x)≠0 by omega)
  have tl := m.1; have tr := m.2.1
  have less : t<x+a := by
    have g := q.2; unfold D at g
    have ty : t≤y := Nat.le_of_not_gt (fun d => m.2.2.2 y j d q.1)
    omega
  have m' := m.after (x:=x) s less (by omega)
  obtain ⟨i,l',r',v',m'',z'⟩ := MinZ.above s b.toFloor m' (by omega)
  obtain ⟨d',k',g',e',_⟩ := cutA s b l' r' v'
  exact .inr ⟨_,v',.inl ⟨(u.after s x).after s i,d',m'',by omega,by omega,by omega,by rw [z']⟩⟩

theorem qLock (s : Size a c) (d : Floor a c P) (l : a-3≤x) (r : x<a)
    (h : edge a P=0 ∨ edge a P=2) :
    ¬Five.small (front (cut a c P x)) (back a (cut a c P x)) := by
  have := s.width; have := s.offset
  rcases h with h|h
  · exact pinQ s d l r (.inr h)
  have g := proper P a; have i := proper P (a+1)
  unfold edge at h
  let j := x-(a-3)
  have hj : j<3 := by unfold j; omega
  have e : a-3+j=x := by unfold j; omega
  have v := eraseOne s j (by omega) (P:=P) (d.pinOK _ (.inr ⟨by omega,by omega⟩))
  rw [e] at v
  rw [frontEq s (by omega),(front7 _).mpr d.three,v,d.mask s,show bit P a=1 by omega,
    show bit P (a+1)=1 by omega]
  have w : toe a P=0 ∨ toe a P=1 := bit01 _ _
  have b : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases w with w|w <;> rcases b with b|b|b <;> rw [w,b] <;> decide

theorem eightPin (s : Size a c) (v : Eight a c t P) (l : x≤2) (p : P x) :
    Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨_,d,_,_,_,o,_⟩ := v
  by_cases e : x=0
  · subst x; exact .inl (.inl (pin0 s d.toFloor))
  by_cases ev : N c P%2=0
  · exact lowTip s l p (by rw [d.sum]; omega)
  by_cases q : Five.small (front (cut a c P x)) (back a (cut a c P x))
  · have key := pinXY s d.toFloor (by omega : x=1 ∨ x=2) q
    have b : Base a c (cut a c P x) := by
      refine ⟨?_,?_,?_⟩
      · intro y r
        have h := d.rangeOK y r.1
        have w := r.2; unfold D at w; unfold middle high; omega
      · rcases key with ⟨f,_,_⟩|⟨f,_,_⟩ <;> omega
      rw [show N c (cut a c P x) = N c P from cPop (by omega) (by omega)]
      omega
    have o' : O a c (cut a c P x) = O a c P := cPop (by omega) (by omega)
    obtain ⟨y,i,j,py⟩ := popPoint (show O a c (cut a c P x)≠0 by omega)
    obtain ⟨b',f,m,w,k⟩ := goO s b ⟨i,j⟩ py
    refine .inr ⟨_,py,.inr (terminal s ⟨b',?_,?_,by rw [w],fun t => False.elim (t w)⟩)⟩
    · rw [f,m]; rcases key with ⟨_,j,_⟩|⟨j,_,_⟩ <;> omega
    left; rw [m]; refine ⟨?_,by omega⟩
    unfold normal; rcases key with ⟨_,j,_⟩|⟨_,j,_⟩ <;> right <;> omega
  exact .inl (.inl q)

theorem eight (s : Size a c) (w : Strips a c) (v : Eight a c t P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Eight a c t) ?_ (v.deck.sz s) v
  intro Q b
  have z := b.z; have d := b.deck; have h := b.edge02; have o := b.o
  have u := b.shut; have m := b.mn; have et := m.toe0
  constructor
  · rintro (j|⟨_,_⟩)
    · exact j (d.quiet s)
    omega
  intro x p
  have tr := m.2.1; have tl := m.1
  by_cases i : x≤2
  · exact eightPin s b i p
  rcases d.rangeOK x p with e|⟨l,r⟩
  · by_cases j : x<c+1
    · exact eightA s w b (by omega) j p
    obtain ⟨b',k,g,r',i',_⟩ := cutO s d ⟨by omega,e⟩ p
    exact minExit s w (u.after s x) b' (by omega) (m.after s (by omega) (by omega)) (by omega)
  by_cases j : x<a
  · exact .inl (.inl (qLock s d.toFloor l j h))
  by_cases k : x<a+2
  · obtain ⟨b',m',g,r',i',_⟩ := cutE s d ⟨by omega,k⟩ p
    exact minExit s w (u.after s x) b' (by omega) (m.after s (by omega) (by omega)) (by omega)
  have ne : x≠a+2 := fun e => m.2.2.2 _ (Nat.le_refl _) tl (e ▸ p)
  obtain ⟨b',n',g,r',i',q⟩ := cutZ s d ⟨by omega,r⟩ p
  rw [ite_eq_right (Ne.symm ne)] at q
  by_cases bn : N c Q%2=0
  · exact onO s w (u.after s x) b' (by omega) (by omega) (by omega) (by omega) (by omega)
  exact .inl (.inr ⟨by rw [b'.sum]; omega,by omega⟩)

#print axioms eight
end
end EdgeEnds
