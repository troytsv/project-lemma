import NearLineMiddlePassCommon
namespace NearPass.Table
open Interval NearRim Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name
variable {n : Name}

def fill (a c : Nat) (P : Board) : Board := fun z => P z ∨ z=3*a+(c-2)
def Lower (a c : Nat) (P : Board) := Zone a c (fill a c P)

theorem State.zone (v : State a c n P) (d : n≠n1) : Zone a c P := by
  refine ⟨v.toFrame,v.prefixC,?_⟩
  intro i j t
  by_cases e : i=3*a+(c-2)
  · subst i;apply v.pin.2.2.2.2.1.mpr
    cases n <;> first | contradiction | rfl
  exact v.prefixD i j t e

theorem State.lower (s : Size a c) (v : State a c n P) : Lower a c P := by
  have := s.width;have := s.offset
  refine ⟨⟨⟨?_,by omega,?_⟩,fun _ l q=>.inl (v.base _ l q)⟩,
    fun _ l q=>.inl (v.prefixC _ l q),?_⟩
  · rintro x (p|rfl)
    · exact v.field.1 _ p
    exact .inr (by omega)
  · rintro x (p|rfl) y l h
    · exact .inl (v.field.2.2 _ p _ l h)
    by_cases t : y<a
    · exact .inl (v.base y t l)
    unfold D at h
    by_cases j : y=3*a+(c-2)
    · exact .inr j
    exact .inl (v.prefixC _ (by omega) (by omega))
  intro i j t
  exact (Classical.em (i=3*a+(c-2))).symm.imp_left (v.prefixD i j t)

theorem fillAttack (g : D a c x (3*a+(c-2))) :
    cut a c (fill a c P) x=cut a c P x := by
  funext z;apply propext
  exact ⟨fun v=>⟨v.1.resolve_right (fun h=>v.2 (h.symm ▸ g)),v.2⟩,
    fun v=>⟨.inl v.1,v.2⟩⟩

theorem onFilled (d : D a c x (3*a+(c-2)) ∨ D a c y (3*a+(c-2)))
    (h : pair a c (fill a c P) x y) (e : y≠3*a+(c-2)) :
    ¬goodAt a c off P x := by
  have t : goodAt a c off (cut a c P x) y := by
    refine ⟨⟨h.1.1.1.resolve_right e,h.1.1.2⟩,?_⟩
    have q : duo a c P x y=duo a c (fill a c P) x y := by
      funext z;apply propext;rw [duoEq,duoEq]
      exact ⟨fun v=>⟨.inl v.1,v.2⟩,fun v=>⟨v.1.resolve_right (by
        rintro rfl;exact d.elim v.2.1 v.2.2),v.2⟩⟩
    change Loss a c off (duo a c P x y)
    rw [q];exact h.1.2
  exact refute t

theorem State.lowC (s : Size a c) (v : State a c n P) (l : i<c-2)
    (r : i≠1) : ¬goodAt a c off P (2*a+i) := by
  have := s.width;have := s.offset
  have p : i≠1 ∨ fill a c P (3*a) := .inl r
  have g := (common s).lo (v.lower s) l p
  rw [fillAttack (by unfold D;omega)] at g
  exact refute g

theorem State.midC (s : Size a c) (v : State a c n P)
    (l : c-2≤i) (r : i<a-4) (d : i≤NearPass.k a c-4 ∨ i%2=0) :
    ¬goodAt a c off P (2*a+i) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have pt : ProtectedTarget a c := (common s).pt
  have f : Zone a c (fill a c P) := v.lower s
  unfold NearPass.k at d
  by_cases t : i≤a+1-c-4
  · have p := f.cPair s pt (j:=i+(c-1)+i%2) (by omega) (by omega) l (by omega) (by omega) (by omega)
    exact onFilled (y:=a+(i+(c-1)+i%2)) (by unfold D;omega) ⟨p.2,p.1⟩ (by omega)
  have p := f.cPair s pt (j:=i+1) (by omega) (by omega) l (by omega) (by omega) (by omega)
  exact onFilled (y:=a+(i+1)) (by unfold D;omega) ⟨p.2,p.1⟩ (by omega)

end
end NearPass.Table
