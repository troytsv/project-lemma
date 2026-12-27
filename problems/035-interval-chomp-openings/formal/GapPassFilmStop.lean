import GapPassFilmTurn
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p
theorem Deck.stop (full:4≤j → ∀ z,z≤a → (P (3*a+z) ↔ z≠j))
    (h:P x) (r:x≤3*a ∨ 3*a+n<x ∧ x<4*a+j) : ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  by_cases l:x≤3*a
  · exact allLow s p.f p.q0 p.q1 (p.upper _ (by omega) (by omega)) _ l
  by_cases l:4*a<x
  · exact (p.cross s l (by omega) h).reject
  by_cases hx:x<3*a+(k+n)
  · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases o:ys a k (cut a c P (3*a+t))%2=1
    · exact p.turn s (by omega) (by omega) o
    exact (p.exit s (by omega) (by omega) (by omega) (.inl (by omega))).reject
  by_cases e:ys a k (cut a c P (3*a+(k+n)))%2=1
  · by_cases u:x=4*a
    · subst x;exact ((p.ends s e).flip (by unfold D;omega)).reject
    rw [show x=3*a+(k+n) by omega]
    exact (p.ends s e).reject
  by_cases u:x=3*a+(k+n)
  · subst x;exact (p.exit s (by omega) (by omega) (by omega) (.inl (by omega))).reject
  have :x=4*a:=by omega
  subst x
  by_cases yn:P (4*a+(k+n))
  · have v:=popDrop (P:=P) (Q:=cut a c P (3*a+(k+n))) (by omega:4*a+k+1≤4*a+(k+n))
      (by omega:4*a+(k+n)<5*a) yn
      (by intro z l r;exact and_congr_right fun _=>by unfold D;omega)
    apply p.dawn s full
    unfold ys at e ⊢;omega
  rw [show 4*a=3*a+a by omega]
  refine (p.exit s (by omega) (by omega) ?_ (.inr yn)).reject
  unfold ys at e ⊢
  rw [popEq (Q:=cut a c P (3*a+(k+n))) (by
    intro z l r
    unfold cut;exact and_congr_right fun g=>by have :z≠4*a+(k+n):=fun s=>yn (s ▸ g);unfold D;omega)]
  omega
#print axioms Deck.stop
end
end Screen.DuoPass.Film
