import EdgeFinishV
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


def UCase (a c : Nat) (P : Board) :=
  Hub a c P ∧ toe a P=1 ∧ notch a c P ∧ pop P (a+c+2) (2*a+1)%2=0

theorem uNeg (s : Size a c) (u : Hub a c P) (t : toe a P=1) (k : notch a c P)
    (r : rim a x) (p : P x) : Good a c (duo a c P x c) := by
  have := s.width; have := s.offset; have := s.even
  unfold rim at r
  have z := notchZ s k
  have q := u.all c (by omega)
  have d : ¬D a c x c := by unfold D; omega
  have nn := cntN s p q d; have oo := cntO s p q d
  rw [ite_eq_right (by omega),ite_eq_left (by omega)] at nn
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at oo
  have zz : Z a c (duo a c P x c)+1=Z a c P := by
    apply popDrop (x:=a+c) (by omega) (by omega) ((k _ (by omega) (by omega)).mpr (by omega))
    intro i l h; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega
  have ee := dropHeads (P:=P) (x:=c) s (by omega) (by omega) r p
  rw [swapped,u.side] at ee
  have v := u.no s
  apply ground s
  refine ⟨⟨floorD s u.toFloor (by omega) (by omega) (by omega) (by omega),?_⟩,?_⟩
  · intro i pi; have w := u.lim _ pi.1.1; unfold plain at w; unfold duo cut D at pi; omega
  apply Line.two <;> omega

theorem uTop (s : Size a c) (e : BaseSupport a c) (u : Hub a c P) (t : toe a P=1)
    (k : notch a c P) (v : pop P (a+c+2) (2*a+1)%2=0)
    (hx : zed a c x) (p : P x) (j : x=a+2 → ¬P (2*a)) :
    Good a c (duo a c P x (a+c+1)) := by
  have := s.width; have := s.offset; have := s.even
  obtain ⟨l,r⟩ := hx
  have z := notchZ s k
  obtain ⟨b,f,g,w,eq,d⟩ := u.highPair s (by omega) (by omega) (by omega) p u.topB
  have zz := cntZ (by omega) (by omega) p u.topB d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at zz
  have mm : pop (duo a c P x (a+c+1)) (a+c+2) (2*a+1)=pop P (a+c+2) (2*a+1) := by
    apply popEq; intro i l' r'; rw [eq _ (by omega)]; exact and_iff_left (by omega)
  by_cases i : x=a+2
  · subst x
    refine e.three b f g ?_ w ?_ (by omega) ?_
    · intro i pi
      have y := u.lim _ pi.1.1; have ne : i≠2*a := fun k => j rfl (k ▸ pi.1.1)
      unfold plain at y ⊢; unfold duo cut D at pi; omega
    · unfold duo; rw [sameToe s (by omega) (by omega),goneToe s]
    rw [pop,bit0 (show ¬duo a c P (a+2) (a+c+1) (2*a) from fun h => j rfl h.1.1)] at mm
    split at mm <;> omega
  have tt := (sameHeads (P:=P) (x:=x) (y:=a+c+1) s (by omega) (by omega) (by omega) (by omega)).2
  refine e.two b f g ?_ w (by omega) (by omega) ?_
  · intro i pi
    have y := u.lim _ pi.1.1; unfold plain at y ⊢; unfold duo cut D at pi; omega
  have no : ¬duo a c P x (a+c+1) (2*a+1) := by
    intro pi; have y := u.lim _ pi.1.1; unfold plain at y; omega
  rw [pop,bit0 no]; split <;> omega

theorem uToe (s : Size a c) (st : Strips a c) (e : BaseSupport a c) (u : Hub a c P)
    (k : notch a c P) (v : pop P (a+c+2) (2*a+1)%2=0) (p : P (a+2)) (q : P (2*a)) :
    Good a c (duo a c P (a+2) (2*a)) := by
  have := s.width; have := s.offset
  obtain ⟨b,f,g,w,eq,_⟩ := u.highPair s (by omega) (by omega) (by omega) p q
  refine vGood s st e ⟨f,b,g,(eq _ (by omega)).mpr ⟨u.topB,by omega,by omega⟩,
    w, fun _ pi => u.lim _ pi.1.1⟩ ?_ ?_ ?_ ?_
  · unfold duo; rw [sameToe s (by omega) (by omega),goneToe s]
  · intro i pi; have y := u.lim _ pi.1.1; unfold plain at y; unfold duo cut D at pi; omega
  · intro i l r; rw [eq _ (by omega),k _ l r]; omega
  rw [pop,ite_eq_left (by omega),bit1 q] at v
  rw [show pop (duo a c P (a+2) (2*a)) (a+c+2) (2*a)=pop P (a+c+2) (2*a) from
    popEq (by intro i b j; rw [eq i (by omega)]; exact and_iff_left (by omega))]
  omega

theorem uGood (s : Size a c) (st : Strips a c) (e : BaseSupport a c)
    (h : UCase a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ _ h
  · rintro Q ⟨u,t,k,v⟩
    have n := (u.no s).1
    refine ⟨safeN s u.toFloor n,?_⟩
    intro x p
    by_cases m : mark a c (cut a c Q x)
    · exact .inl m
    obtain ⟨l,g⟩ := must s u.toFloor n t p m
    have a1 := u.lim _ p; unfold plain at a1
    by_cases y : x<a
    · exact u.replyLow s t l (by omega) p m
    by_cases j : x<a+2
    · exact solved (u.all c (by omega)) (by unfold D; omega) (uNeg s u t k ⟨by omega,j⟩ p)
    by_cases z : x<a+c+1
    · by_cases w : x=a+2 ∧ Q (2*a)
      · obtain ⟨rfl,q⟩ := w
        exact solved q (by unfold D; omega) (uToe s st e u k v p q)
      exact solved u.topB (by unfold D; omega)
        (uTop s e u t k v ⟨by omega,z⟩ p (fun eq q => w ⟨eq,q⟩))
    by_cases j' : x=a+c+1
    · subst x
      have q := (k (a+c) (by omega) (by omega)).mpr (by omega)
      apply solved q (by unfold D; omega)
      rw [swapped]
      exact uTop s e u t k v ⟨by omega,by omega⟩ q (by omega)
    obtain ⟨y,m1,m2,q,ne⟩ := popOther (by omega) (by omega) p v
    obtain ⟨b,f,g',w,eq,d⟩ := u.highPair s (by omega) (by omega) (by omega) p q
    have tt := (sameHeads (P:=Q) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)).2
    refine reply q d ⟨⟨f,b,g',(eq _ (by omega)).mpr ⟨u.topB,by omega,by omega⟩,
      w,fun _ pi => u.lim _ pi.1.1⟩,by omega,?_,?_⟩
    · intro i l' r'; rw [eq _ (by omega),k _ l' r']; omega
    have mm := cnt (l:=a+c+2) (r:=2*a+1) (by omega) (by omega) p q d
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at mm
    omega
  exact ⟨2*a+1,fun x p => by have m := h.1.lim _ p; unfold plain at m; omega⟩

#print axioms uGood

end
end Rim.EdgeFinish
