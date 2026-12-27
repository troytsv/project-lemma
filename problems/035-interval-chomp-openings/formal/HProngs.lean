import HShort
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

/-- A chain opposite a star. Odd bottom size forces paired isolates. -/
structure Prongs (a c d : Nat) (P : Board) : Prop where
  row : Row a c d P
  p : P a
  q : P (2*a-1)
  limit : ∀ z, a≤z → P z → z=a ∨ z=2*a-1
  level : bot a P%2=1

theorem Prongs.base (s : Prongs a c d P) (g : Frame a c r d)
    (u : x<a) (l : x=0 ∨ c-1≤x) (e : x<d ∨ a-3≤x) : P x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  rcases l with h|h
  · exact s.row.2.2 _ s.p _ e (by unfold D; omega)
  exact s.row.2.2 _ s.q _ e (by unfold D; omega)

theorem Prongs.guard (s : Prongs a c d P) (g : Frame a c r d) (x : Nat) :
    ¬triple a (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  intro t
  have k (j) (v : 1≤j) (w : j≤3) (n : x≠a-j) : cut a c P x (a-j) :=
    ⟨s.base g (by omega) (by omega) (by omega),by unfold D; omega⟩
  have u : x=a-1 := Classical.byContradiction fun e=>t.1 (k _ (by omega) (by omega) e)
  exact t.2.mp (k _ (by omega) (by omega) (by omega)) (k _ (by omega) (by omega) (by omega))

theorem Prongs.even (s : Prongs a c d P) (g : Frame a c r d) : pop P 1 (c-1)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have h (j) (l : 1≤j) (u : j≤3) := s.base g (x:=a-j) (by omega) (by omega) (by omega)
  have t := s.level
  rw [endCount g s.row,bit1 (h _ (by omega) (by omega)),
    bit1 (h _ (by omega) (by omega)),bit1 (h _ (by omega) (by omega)),
    Gap.add P (j:=1) (by omega) (by omega),
    Gap.add P (l:=1) (j:=c-1) (by omega) (by omega),
    popfull (l:=c-1) (by intro y l k; exact s.base g (by omega) (by omega) (by omega)),
    popfull (l:=0) (by intro y l k; exact s.base g (by omega) (by omega) (by omega))] at t
  omega

theorem prongClear (g : Frame a c r d) (s : Prongs a c d P)
    (l : x<a) (p : P x) (w : x=0 ∧ y=2*a-1 ∨ c-1≤x ∧ y=a) :
    cut a c P x y ∧ cut a c P y x ∧ Loss a c (triple a) (duo a c P x y) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have h : a≤y := by omega
  have q : P y := by rcases w with ⟨_,rfl⟩|⟨_,rfl⟩; exact s.q; exact s.p
  have sh (z) (u : duo a c P x y z) : z<a := by
    apply Nat.lt_of_not_ge; intro t
    have := s.limit z t u.1.1
    have := u.2; have := u.1.2; unfold D at *; omega
  refine ⟨⟨q,by unfold D; omega⟩,(before (by omega)).mpr p,
    (bare g (next (next s.row x) y) sh).mpr ⟨mt (sameGuard g (.inr h)).mp (s.guard g x),?_⟩⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [intact]; have := bd l p c; have := s.level; omega

end
end EvenH
