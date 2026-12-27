import EdgeFinishLExit
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Endgame (a c : Nat) (P : Board) : Prop where
  shut : Shut a c P
  before : ∀ i, i<2*a → (P i ↔ initial a c i ∧ i≠a+c-1)
  zone : ∀ i, P i → i<2*a+c-1 ∨ i=3*a
  tip : P (3*a) ↔ P (2*a)
  alt : ¬(P (2*a) ∧ P (2*a+1))
  link : P (2*a+2) ↔ P (2*a) ∨ P (2*a+1)
  paired : Kept P (HP a c)

theorem Endgame.all (s : Size a c) (u : Endgame a c P) : AllLow a c P := by
  have := s.width; have := s.offset
  intro i h
  exact (u.before i (by omega)).mpr ⟨.inl h,by omega⟩

theorem Endgame.floor (s : Size a c) (u : Endgame a c P) : Floor a c P := by
  have := s.width; have := s.offset
  constructor
  · intro i h; unfold pin at h
    rw [u.before _ (by omega)]; unfold initial hole; omega
  intro x h _ y l r; unfold zed at h; exact u.all s y (by omega)

theorem Endgame.mid (_s : Size a c) (u : Endgame a c P)
    (l : a-3≤x) (r : x<2*a) (k : x≠a+c-1) : P x := (u.before _ r).mpr ⟨.inr l,k⟩

theorem Endgame.shape (s : Size a c) (u : Endgame a c P) (p : P x) :
    initial a c x ∧ x≠a+c-1 ∧ (x<2*a+c-1 ∨ x=3*a) := by
  have := s.width; have := s.offset
  have h := u.zone _ p
  by_cases k : x<2*a
  · exact ⟨((u.before _ k).mp p).1,((u.before _ k).mp p).2,h⟩
  exact ⟨.inr (by omega),by omega,h⟩

theorem Endgame.data (s : Size a c) (u : Endgame a c P) :
    N c P%2=0 ∧ O a c P%2=0 ∧ O a c P≠0 ∧ edge a P=2 ∧ toe a P=1 ∧ Z a c P%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have nn := fullNO s (u.all s)
  have ee : edge a P=2 := by
    unfold edge
    rw [bit1 (u.mid (x:=a) s (by omega) (by omega) (by omega)),
      bit1 (u.mid (x:=a+1) s (by omega) (by omega) (by omega))]
  have tt : toe a P=1 := bit1 (u.mid s (by omega) (by omega) (by omega))
  have k : notch a c P := by
    intro i l r; rw [u.before _ (by omega)]; unfold initial hole; omega
  have := notchZ s k
  omega

theorem Endgame.cutL (s : Size a c) (u : Endgame a c P)
    (l : c+2≤x) (r : x<a+4-2*c) (v : Kept (cut a c P x) (HP a c)) :
    LR a c (duo a c P x (c+1)) := by
  have := s.width; have := s.offset
  have p := u.all s x r; have q := u.all s (c+1) (by omega)
  have d : ¬D a c x (c+1) := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn zz
  rw [ite_eq_left (by omega),ite_eq_left (by omega)] at oo
  have h := u.data s
  refine ⟨floorD s (u.floor s) (by omega) (by omega) (by omega) (by omega),
    (u.shut.after s _).after s _,?_,⟨?_,?_,?_⟩,by omega,by omega,by omega,?_⟩
  · intro i pi
    have k := u.shape s pi.1.1; unfold initial hole at k
    unfold plain; unfold duo cut D at pi; omega
  · exact (duo_eq ..).mpr ⟨u.mid s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩
  · exact (duo_eq ..).mpr ⟨u.mid s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩
  · exact (duo_eq ..).mpr ⟨u.mid s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩
  intro i j k
  unfold duo cut
  rw [show P i ∧ ¬D a c x i ↔ P j ∧ ¬D a c x j from v i j k]
  apply and_congr_right; intro _
  unfold HP Adj at k; unfold D; omega

theorem Endgame.evenL (s : Size a c) (u : Endgame a c P)
    (l : c+2≤x) (r : x<a+4-2*c) (ev : x%2=0) : Kept (cut a c P x) (HP a c) := by
  have := s.width; have := s.offset; have := s.even
  intro i j k; unfold cut
  rw [u.paired i j k]; apply and_congr_right; intro _
  unfold HP Adj at k; unfold D; omega

theorem Endgame.oddL (s : Size a c) (st : Strips a c) (u : Endgame a c P)
    (l : c+2≤x) (r : x<a+4-2*c) (ev : x%2≠0) :
    Good a c (duo a c P x (a+3)) := by
  have := s.width; have := s.offset; have := s.even
  have p := u.all s x r; have q := u.mid (x:=a+3) s (by omega) (by omega) (by omega)
  have d : ¬D a c x (a+3) := by unfold D; omega
  have oo := cntO s p q d
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at oo
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at zz
  have h := u.data s
  have et := sameHeads (P:=P) (x:=x) (y:=a+3) s (by omega) (by omega) (by omega) (by omega)
  refine st.switch (P:=duo a c P x (a+3)) ((u.shut.after s _).after s _)
    (floorD s (u.floor s) (by omega) (by omega) (by omega) (by omega)) ?_
    ((duo_eq ..).mpr ⟨u.mid s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩)
    (by omega) (by omega) (by omega) (by omega) ?_
  · intro i pi
    have k := u.shape s pi.1.1; unfold initial hole at k
    unfold plain Jay; unfold duo cut D at pi; omega
  unfold jCount
  rw [popAdd _ (show a+c+2≤a+x by omega) (show a+x≤2*a+4-2*c by omega),
    popfull (r:=a+x) (by intro i l' r'; exact (duo_eq ..).mpr ⟨u.mid s (by omega) (by omega) (by omega),by unfold Gone D; omega⟩),
    pop0 (l:=a+x) (by intro i l' r' pi; unfold duo cut D at pi; omega)]
  omega

theorem Endgame.replyO (s : Size a c) (st : Strips a c) (u : Endgame a c P)
    (l : low a c x) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even
  obtain ⟨m,r⟩ := l
  by_cases j : x=c+1
  · subst x
    apply solved (u.all s (c+2) (by omega)) (by unfold D; omega)
    rw [swapped]
    exact lGood s st (u.cutL s (by omega) (by omega) (u.evenL s (by omega) (by omega) (by omega)))
  by_cases v : x%2=0
  · exact solved (u.all s (c+1) (by omega)) (by unfold D; omega)
      (lGood s st (u.cutL s (by omega) r (u.evenL s (by omega) r v)))
  exact solved (u.mid (x:=a+3) s (by omega) (by omega) (by omega)) (by unfold D; omega)
    (u.oddL s st (by omega) r v)

#print axioms Endgame.replyO

end
end Rim.EdgeFinish
