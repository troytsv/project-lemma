import GTwin
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def keep (a c r d m i : Nat) (P : Board) :=
  Lane a c r d m i P ∧ ¬bell d m P ∧ even a r P

theorem laneEven (g : F a c r d m s) (f : Lane a c r d m i P)
    (u : ¬bell d m P) (e : even a r P) : lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine closeFamily (I:=keep a c r d m i) ⟨f,u,e⟩ ⟨_,f.small⟩ (fun _ p=>p.2.1) ?_
  rintro Q ⟨b,k,h,v,w⟩ x ⟨p,t⟩
  by_cases l : x<a
  · have no (q : lost a c d m Q) := (recursion.mp q).2 ⟨x,p,t⟩
    by_cases y : low a r Q=0
    · have z := b.highOnly g (fun _ q p=>by
        have := contains (Nat.zero_le _) q p; unfold low at y; omega)
      exact False.elim (no (armEven g z.1 k h (by rwa [z.2])))
    by_cases z : high a r Q=0
    · have j := b.lowOnly g (fun _ l u p=>by
        have := contains l u p; unfold high at z; omega)
      exact False.elim (no (armEven g j.1 k h (by rwa [j.2])))
    exact False.elim (b.reply g h v w y z l p t)
  have := b.small _ p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  change T a Q j at p
  by_cases y : j<r
  · have := ld (c:=c) g.toRange y p
    obtain ⟨i',_,u,q⟩ := popPoint (show low a r (cut a c Q (a+j))≠0 by omega)
    have := ld (c:=c) g.toRange u q
    refine ⟨_,q,(b.smallStep _).smallStep _,?_,?_⟩
    · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact k
    unfold even duo; rw [intact,intact]; omega
  have := hd (c:=c) g.toRange (by omega) (by omega) p
  obtain ⟨i',l,u,q⟩ := popPoint (show high a r (cut a c Q (a+j))≠0 by omega)
  have := hd (c:=c) g.toRange l u q
  refine ⟨_,q,(b.smallStep _).smallStep _,?_,?_⟩
  · unfold duo; rw [guardUp g (by omega),guardUp g (by omega)]; exact k
  unfold even duo; rw [intact,intact]; omega

#print axioms laneEven

end
end EvenG
