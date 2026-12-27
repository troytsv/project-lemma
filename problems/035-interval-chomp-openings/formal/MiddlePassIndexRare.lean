import MiddlePassIndexFlags
import MiddlePassMidD
namespace MiddlePass.Table
open Interval Rim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.rare (s : Size a c) (v : State a c n49 P) (r : Wide a c i)
    (h : i≤k a c) : ¬goodAt a c off P (2*a+i) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  have := r.1;have := r.2.2
  apply refute (y:=2*a-1)
  refine ⟨survives (v.prefixC _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply ex2 s (h:=a-2) (i:=i) (duoFrame v.toFrame (by omega) (by omega)) _ _ (.inl rfl) (by omega)
  · intro j l t
    change duo a c P _ _ j ↔ _
    rw [duoBefore (by omega) (by omega),and_iff_right (v.prefixC _ l (by omega))];omega
  intro z l
  change duo a c P _ _ z ↔ _
  rw [duoEq];unfold D
  constructor
  · rintro ⟨p,t⟩
    have : z≠3*a-2 := by intro e;subst z;have := v.pin.2.1.mp p;contradiction
    omega
  intro t
  by_cases d : z=3*a-3
  · exact ⟨d.symm ▸ (v.pin.1.mpr rfl),by omega⟩
  exact ⟨v.prefixC _ (by omega) (by omega),by omega⟩

theorem State.offside (s : Size a c) (pr : Anchor.Pen.Law a c) (sh : Short a c)
    (cover : CoverLaw a c) (v : State a c n P) (r : Wide a c i) (h : i≤a-6) :
    ¬goodAt a c off P (2*a+i) := by
  by_cases q : n=n49
  · subst n
    by_cases y : i≤k a c
    · exact v.rare s r y
    exact refute (v.zero s cover (.inr rfl) r (by omega)).1
  by_cases l : n=n1
  · subst n
    exact refute (v.opening s r .z 0 rfl rfl (.inl rfl) (plain s pr h)).1
  by_cases d : (flags n).z ∧ i≤k a c
  · exact refute (v.zMatch s pr r h d.2 d.1 q).1
  apply refute (v.pMatch s pr sh r h _ _ q).1
  · by_cases e : (flags n).z
    · exact .inl (Nat.lt_of_not_ge (fun g=>d ⟨e,g⟩))
    exact .inr (Bool.eq_false_iff.mpr e)
  cases n <;> first | contradiction | rfl

theorem State.restD (s : Size a c) (pr : Anchor.Pen.Law a c) (v : State a c n P)
    (l : 3*a≤x) (u : x<4*a-3) (h : x≠3*a+(c-2)) : ¬goodAt a c off P x := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  by_cases r : x=3*a
  · subst x
    intro p
    have d := v.pin.2.2.2.1.mp p.1
    cases n <;> try contradiction
    have w : Wide a c (k a c-3) := by unfold Wide k;omega
    exact refute (v.opening s w .o 20 rfl rfl (.inr ⟨by omega,.inr rfl⟩)
      (viaX s pr (by unfold k;omega))).2 p
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  exact v.d s (by omega) (by omega) (by omega)

end
end MiddlePass.Table
