import CoastPassArc
import CoastPassTip
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c k n i j r x y z t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000


structure Returns (a c k n : Nat) : Prop where
  gaps : Gaps a c k n
  simple : Simple a c k n
  first : First a c k n
  nil : none a c k n
  wings : Wings a c k n

theorem excludeEdge (s : Bounds a c k n) (h : earlier a c n P)
    (g : Returns a c k n) (w : DuoPass.Two a c n)
    (l : k<x) (u : x≤a) : ¬goodAt a c off P (4*a+x) := by
  intro p
  have b:=select s h g.simple l u p
  have v:=empty s h b g.first p
  by_cases e : pop (remnant a k x P) (k+2) x%2=0
  · exact (wedgeEven s h b v g.wings e).reject p
  by_cases d : x=a
  · subst x
    by_cases z : remnant a k a P (k+2)
    · exact (wedgeTwo s h b v w z (by omega)).reject p
    exact (wedgeNone s h b v g.nil z).reject p
  exact (wedgeOdd s h b v g.wings d (by omega)).reject p

theorem locked (s : Bounds a c k n) (h : earlier a c n P)
    (g : Returns a c k n) (w : DuoPass.Two a c n)
    (a₀ : ∀ {P}, Room a c (3*a) P →
      (∀ t, t<a → (P (3*a+t) ↔ t≠n+1)) → (∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) → Loss a c off P)
    (d : x<base a n) (p : goodAt a c off P x) : ∃ i, slot n i ∧ x=4*a+i := by
  by_cases y : x<4*a
  · exact False.elim (excludeQ s h g.gaps y p)
  by_cases z : x=4*a
  · subst x; exact False.elim ((capA s h a₀).reject p)
  by_cases b : 5*a<x
  · exact False.elim (excludeB s h g.gaps b d p)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
  by_cases t : i≤k
  · exact ⟨i,ridge s h g.simple (by omega) t p,rfl⟩
  exact False.elim (excludeEdge s h g w (by omega) (by omega) p)

theorem link (s : Params a c r n) (l : 10≤n) (w : 3*n≤r)
    (g : Returns a c (a-c) n) (m : DuoPass.Rows a c n)
    (a₀ : ∀ {P}, Room a c (3*a) P →
      (∀ t, t<a → (P (3*a+t) ↔ t≠n+1)) → (∀ t, P (4*a+t) ↔ 1≤t ∧ t≤n) → Loss a c off P) :
    Tests a c r n :=
  ⟨fun _ h _ d _ p=>locked (bounds s l w) h g (m.twoCases s l) a₀ d p,
    (DuoPass.checks s l m).1,(DuoPass.checks s l m).2⟩

#print axioms locked
#print axioms link
end
end Screen.Coast
