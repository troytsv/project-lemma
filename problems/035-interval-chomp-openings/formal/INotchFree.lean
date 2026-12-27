import INotchB
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def extra (a s t : Nat) (P : Board) (x : Nat) :=
  x=2*a+(t-1) ∧ t+1=s ∧ ¬T a P s
def nearSide (a r s t : Nat) (P : Board) (x : Nat) :=
  (a+s≤x ∧ x<a+r) ∨ x=2*a ∨ extra a s t P x
def farSide (a t x : Nat) := 3*a≤x ∧ x<3*a+t

theorem Notch.free (g : Zone a c r d m s) (b : Notch a c r d s t P) (u : a≤x)
    (w : win a c P x) : nearSide a r s t P x ∨ farSide a t x := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.short; have := b.enough
  unfold nearSide extra farSide
  by_cases l : 2*a≤x
  · have := b.roof _ l w.1
    by_cases k : x<2*a+t ∧ 2*a<x
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      by_cases v : t<s-1 ∨ T a P s ∨ j<t-1
      · obtain ⟨y,_,p⟩ := b.hitC g (j:=j) (by omega) (by omega) v
        exact False.elim (deny w.2 p)
      exact .inl (.inr (.inr ⟨by omega,by omega,fun z=>v (.inr (.inl z))⟩))
    omega
  by_cases h : x=a ∨ a+r≤x
  · obtain ⟨y,_,p⟩ := b.drop g.toShape u w.1 (by omega)
    exact False.elim (deny w.2 p)
  by_cases h1 : a+s≤x
  · omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨y,_,p⟩ := b.hitB g (j:=j) (by omega) (by omega) w.1
  exact False.elim (deny w.2 p)

theorem Notch.step (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (k : nearSide a r s t P x ∨ farSide a t x) :
    Notch a c r d s t (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.short; have := b.enough
  unfold nearSide extra farSide at k
  refine ⟨⟨b.front.cutAt (by omega),fun j v h=>⟨b.side j v h,by unfold D; omega⟩,
    (before (by omega)).mpr b.fixed⟩,b.enough,b.short,b.odd,?_,?_,fun z u p=>b.roof _ u p.1⟩
  · intro j h; exact (before (by omega)).trans (b.block j h)
  intro j l h z
  have y : t<s-1 ∨ T a P s ∨ j<t-1 := z.imp_right (Or.imp_left (fun p=>p.1))
  refine ⟨b.lock j l h y,?_⟩
  unfold D
  rcases k with ((k|k|⟨k,h1,w⟩)|k) <;> try omega
  rcases y with y|y|y <;> first | omega | exact False.elim (w y)
end
end Isle
