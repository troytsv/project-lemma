module

public import Proof.Listed

@[expose] public section

namespace Thin
open Zebra

/-- Add q tiles at the left. The input is a physical ordered list. The
    two chosen edges can occur in either direction or at the closing slot.
    They need no supplied layer, and the two recovered layers can differ.
    New left edges have the original coordinates, while all old points
    and all other old edges move right by t. -/
theorem extend {r n m t : ℕ} {c : Bool} {f : Fin m → Cell (3*r+1) n}
    {x y u v : Point}
    (hr : 3≤r) (path : IsPath (Leap r) f) (close : c=true → Closes (Leap r) f)
    (b₀ : Boundary r 0 x y) (e₀ : Link c f x y)
    (b₁ : Boundary r 1 u v) (e₁ : Link c f u v)
    (q : ℕ) (eq : t=(4*r+2)*q) :
    ∃ g : Fin (m+2*(r+1)*t) → Cell (3*r+1) (n+t), IsPath (Leap r) g ∧
      (c=true → Closes (Leap r) g) ∧ Preserves c t f g ∧
      (∀ z, (∃ i, coords (g i) = shift t z) ↔ (∃ i, coords (f i) = z)) ∧
      (∀ z, z.2<t → Band r z → ∃ i, coords (g i) = z) ∧
      (∀ a b, Link c f a b → ¬ Ends x y a b → ¬ Ends u v a b →
        Link c g (shift t a) (shift t b)) ∧
      Link c g x y ∧ Link c g u v := by
  have hm : 0<m := by obtain ⟨i,_⟩ := e₀; omega
  obtain ⟨A,L⟩ := record hm path.1
  have inside : ∀ ⦃z⦄, A.Has z → OnBoard r n z := fun _ h => L.inside h
  have valid : A.Valid c (Jump r) := fun _ _ e => Link.jump path close (L.link.1 e)
  have edge₀ := L.link.2 e₀
  have edge₁ := L.link.2 e₁
  have inBoard {a b : Point} (e : Link c f a b) : OnBoard r n b := by
    obtain ⟨_,j,_,rfl,_⟩ := e
    exact bounded (f j)
  obtain ⟨k,hk,rfl,rfl⟩ := identify (valid edge₀) b₀ (inBoard e₀)
  obtain ⟨l,hl,rfl,rfl⟩ := identify (valid edge₁) b₁ (inBoard e₁)
  have R : Ready r n k l c A := ⟨inside,valid,edge₀,edge₁⟩
  obtain ⟨C,G⟩ := gain hr hk hl R q
  rw [← eq] at G
  have length : m+2*(r+1)*t=C.n := by rw [G.size,L.1]
  have visit : Trail r (n+t) C := ⟨G.ready.inside,fun _ _ h => G.ready.valid (.inl h)⟩
  obtain ⟨g,P,V⟩ := read_trail visit length
  have J : Reads C g := ⟨length.symm,V⟩
  refine ⟨g,P,?_,L.preserves J G.order,?_,?_,?_,J.link.1 G.ready.left0,J.link.1 G.ready.left1⟩
  · intro a
    have := (close a).1
    exact J.closes G.ready.valid (by omega) a
  · intro z
    exact J.has.symm.trans ((G.old z).trans L.has)
  · intro z h m'
    exact J.has.1 (G.middle z h m')
  intro a b old p d
  exact J.link.1 (G.kept (L.link.2 old) p d)

end Thin
