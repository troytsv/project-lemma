import EdgeEndsRight
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

variable {v : Nat}

structure StartB (a c v : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  side : v=a ∨ v=a+2
  exactB : ∀ y, y<a+v → (P y ↔ initial a c y ∧ y≠v)
  bound : ∀ y, P y → y<a+v ∨ (2*a+v+1-c≤y ∧ y<2*a+v)
  even : pop P (2*a+v+1-c) (2*a+v)%2=0

theorem StartB.al (s : Size a c) (u : StartB a c v P) : AllLow a c P := by
  have := u.side; have := s.offset; have := s.width
  intro x h; exact (u.exactB _ (by omega)).mpr ⟨.inl h,by omega⟩

theorem StartB.present (s : Size a c) (u : StartB a c v P) (l : a≤x) (r : x<a+v)
    (e : x≠v) : P x := by
  have := s.width
  exact (u.exactB _ r).mpr ⟨.inr (by omega),e⟩

theorem StartB.mask (s : Size a c) (u : StartB a c v P) :
    (v=a ∧ edge a P=1 ∧ toe a P=1 ∧ Z a c P=c-1 ∧ ¬P a) ∨
    (v=a+2 ∧ edge a P=2 ∧ toe a P=0 ∧ Z a c P=c-2 ∧ MinZ a c (a+3) P) := by
  have := s.width; have := s.offset; have := u.side
  have q : ¬P v := fun b => ((u.exactB v (by omega)).mp b).2 rfl
  have p1 := u.present s (x:=a+1) (by omega) (by omega) (by omega)
  rcases u.side with rfl|rfl
  · left; refine ⟨rfl,by unfold edge; rw [bit0 q,bit1 p1],bit1 (u.present s (by omega) (by omega) (by omega)),?_,q⟩
    unfold Z; rw [popfull (by intro z i j; exact u.present s (by omega) (by omega) (by omega))]; omega
  right
  have m : MinZ a c (a+3) P := ⟨by omega,by omega,u.present s (by omega) (by omega) (by omega),
    fun z i j b => q (by rwa [show a+2=z by omega])⟩
  refine ⟨rfl,by unfold edge; rw [bit1 p1,bit1 (u.present s (x:=a) (by omega) (by omega) (by omega))],
    bit0 q,?_,m⟩
  unfold Z
  rw [popAdd _ (show a+2≤a+3 by omega) (by omega),
    pop0 (l:=a+2) (by intro z i j; exact m.2.2.2 _ i j),
    popfull (by intro z i j; exact u.present s (by omega) (by omega) (by omega))]; omega

theorem StartB.free (s : Size a c) (u : StartB a c v P)
    (l : 3≤x) (r : x≤c) (k : low a c y) : Clear a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := u.side
  obtain ⟨i,j⟩ := k
  intro z p
  have h := u.bound z p.1.1
  have b : initial a c z ∨ 2*a+v+1-c≤z := by
    rcases h with h|h
    · exact .inl ((u.exactB _ h).mp p.1.1).1
    exact .inr h.1
  unfold initial hole at b; unfold duo cut D at p; unfold plain; omega

theorem StartB.across (s : Size a c) (w : Strips a c) (u : StartB a c v P)
    (l : 3≤x) (r : x≤c) (k : low a c y) (p : P x) (q : P y)
    (z : Z a c (cut a c P x)%2=1) : Good a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have d := u.free s l r k
  obtain ⟨nn,oo⟩ := fullNO s (u.al s)
  rcases u.mask s with ⟨_,h,t,_⟩|⟨_,h,_,_,mn⟩
  · exact anchorFour s u.toFloor (by omega) (by omega) h t l r k p q z d
  have mn' := (holdA s mn l (by omega) z).o (x:=y) s k
  obtain ⟨i,j⟩ := k
  have e : ¬D a c x y := by unfold D; omega
  have n := cntN s p q e; have o := cntO s p q e
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at n
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at o
  have zz : Z a c (duo a c P x y)=Z a c (cut a c P x) := cPop (by omega) (by omega)
  have hh := (sameHeads (P:=P) (x:=x) (y:=y) s l (by omega) (by omega) (by omega)).1
  exact eight s w ⟨(u.shut.after s _).after s _,⟨floorD s u.toFloor l (by omega)
    (by omega) (by omega),d⟩,mn',by omega,by omega,by omega,by omega⟩

theorem StartB.late (s : Size a c) (w : Strips a c) (u : StartB a c v P)
    (p : P x) (l : c+1≤x) (r : x<a+4-2*c) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have al := u.al s; obtain ⟨n,o⟩ := fullNO s al
  by_cases k : x=c+1
  · subst x
    have q := al (c+2) (by omega)
    have g : ¬D a c (c+1) (c+2) := by unfold D; omega
    apply solved q g
    have nn := cntN s p q g; have oo := cntO s p q g; have zz := cntZ (by omega) (by omega) p q g
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at nn zz
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at oo
    obtain ⟨h,t⟩ := sameHeads (P:=P) (x:=c+1) (y:=c+2) s (by omega) (by omega) (by omega) (by omega)
    have side := u.side
    have d : Deck a c (duo a c P (c+1) (c+2)) := by
      refine ⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩
      intro z b; have h := u.bound _ b.1.1; have g := b.1.2; unfold D at g
      have i := ((u.exactB z (by omega)).mp b.1.1).1; unfold initial hole at i; omega
    rcases u.mask s with ⟨_,e,_,z,_⟩|⟨_,e,_,z,_⟩
    · exact w.three ((u.shut.after s _).after s _) d (by omega) (by omega) (by omega) (by omega)
    exact w.five ((u.shut.after s _).after s _) d (by omega) (by omega) (by omega) (by omega)
  rcases u.mask s with ⟨_,_,t,_⟩|⟨_,_,_,_,mn⟩
  · apply solved (al 3 (by omega)) (by unfold D; omega)
    rw [swapped]
    exact u.across s w (by omega) (by omega) ⟨l,r⟩ (al 3 (by omega)) p (by rw [truncZ s (onToe t)])
  apply solved (al 4 (by omega)) (by unfold D; omega)
  rw [swapped]
  refine u.across s w (by omega) (by omega) ⟨l,r⟩ (al 4 (by omega)) p ?_
  have m := mn.after (x:=4) s (by omega) (by omega)
  have z : Z a c (cut a c P 4)=1 := by
    apply popSingle (by omega) (by omega) m.2.2.1
    intro z i j q; have b := q.2; unfold D at b
    have h : a+3≤z := Nat.le_of_not_gt fun e => m.2.2.2 _ i e q
    omega
  rw [z]

#print axioms StartB.late
end
end EdgeEnds
