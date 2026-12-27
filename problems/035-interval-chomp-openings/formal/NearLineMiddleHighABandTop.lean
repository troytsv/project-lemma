import NearLineMiddleHighABandHigh
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

namespace Mid

theorem State.pairD (s : Size a c) (u : State a c j P) (p : P x) (l : 3*a≤x)
    (h : x<3*a+j) : ∃ y, cut a c P x y ∧ State a c j (duo a c P x y) := by
  have := s.offset;have := s.width;have := u.hi
  have t : ∃ y, P y ∧ y≠x ∧ 3*a≤y ∧ y<3*a+j ∧
      pop (duo a c P x y) (3*a) (3*a+(c-2))%2=0 ∧
      pop (duo a c P x y) (3*a+(c-2)) (3*a+j)%2=0 := by
    by_cases v : x<3*a+(c-2)
    · obtain ⟨y,i,r,q,e⟩ := popOther l v p u.start
      have := u.lo
      have m := duoCount (a:=a) p q e.symm l v i r (by omega) c
      have := u.start
      refine ⟨_,q,e,i,by omega,by omega,?_⟩
      unfold duo; rw [cPop (by unfold k at *;omega) (by omega),cPop (by unfold k at *;omega) (by omega)]
      exact u.stop
    obtain ⟨y,i,r,q,e⟩ := popOther (by omega) h p u.stop
    have m := duoCount (a:=a) p q e.symm (by omega : 3*a+(c-2)≤x) h i r (by unfold k at *;omega) c
    have := u.stop
    refine ⟨_,q,e,by omega,r,?_,by omega⟩
    unfold duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
    exact u.start
  obtain ⟨y,q,e,i,r,w,g⟩ := t
  refine ⟨_,survives q e (by unfold k at *;omega),duoFrame u.frame (by omega) (by omega),
    u.lo,u.hi,fun _ b=>u.zone _ b.1.1,?_,?_,?_,?_,?_,w,g⟩
  · intro z d t; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.left _ d t)
  · intro z d t; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.right _ d t)
  · intro z d t; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ d t)
  · unfold above duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.bEven
  unfold T duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]; exact u.cEven

theorem State.reply (s : Size a c) (hall : HallLaw a c) (sh : ShellLaw a c)
    (u : State a c j P) (p : P x) (l : a≤x) (h : x<2*a)
    (hl : HighLaw a c) (w : Loss a c off (cut a c P x)) :
    ∃ y j', cut a c P x y ∧ State a c j' (duo a c P x y) := by
  have := s.offset;have := s.width;have := s.even
  have r := u.last s
  have k' := u.hi
  by_cases v : x<a+(c-2)
  · exfalso; apply (recursion.mp w).2
    by_cases e : x%2=a%2
    · exact ⟨_,(both p r (by omega) (by omega) (by omega) (sh (u.shell s l v p e))).1⟩
    exact ⟨_,u.lowOdd s l v p e⟩
  by_cases b : x=2*a-1
  · subst x; exfalso; apply (recursion.mp w).2
    have t := u.left a (by omega) (by omega)
    exact ⟨_,(both t p (by omega) (by omega) (by omega) (sh (u.shell s (by omega) (by omega) t rfl))).2⟩
  by_cases e : T a (cut a c P x) a%2=0
  · exfalso; apply (recursion.mp w).2
    exact ⟨_,(both p r b (by omega) (by omega) (rail s hl hall (u.lastEven s (by omega) (by omega) p e))).1⟩
  obtain ⟨i,g,q⟩ := u.lastOdd s (by omega) (by omega) e
  exact ⟨_,_,survives q (by omega) (by omega),u.restore s i g p q⟩

theorem state (s : Size a c) (hl : HighLaw a c) (hall : HallLaw a c) (sh : ShellLaw a c)
    (u : State a c j P) : Loss a c off P := by
  have := s.offset;have := s.width
  induction e : count P (4*a) using Nat.strongRecOn generalizing j P with
  | ind n ih =>
    have z : ∀ x, P x → x<4*a := by
      intro x p;have := u.zone x p;have := u.hi;unfold k at *;omega
    apply recursion.mpr;refine ⟨fun t=>t,?_⟩
    rintro ⟨x,p,w⟩
    by_cases l : x<a
    · exact u.free s hl x l ⟨p,w⟩
    have d : ∃ y j', cut a c P x y ∧ State a c j' (duo a c P x y) := by
      by_cases h : x<2*a
      · exact u.reply s hall sh p (by omega) h hl w
      by_cases i : x<3*a
      · exfalso
        have b := u.hi
        exact meetC s hall u.frame (u.left _ (by omega) (by omega)) (by
          intro t q;have := u.zone _ q;omega) u.bEven u.cEven (u.row _ (by omega) (by omega))
          (by omega) i p w
      obtain ⟨y,q,g⟩ := u.pairD s p (by omega) (by have := u.zone x p; omega)
      exact ⟨_,_,q,g⟩
    obtain ⟨y,t,q,g⟩ := d
    have h := dropSize a c p _ (z x p)
    have i := dropSize a c q _ (z y q.1)
    exact (recursion.mp w).2 ⟨_,q,ih _ (Nat.lt_trans i (e ▸ h)) g rfl⟩

#print axioms state
end Mid
end
end NearPass.Band
