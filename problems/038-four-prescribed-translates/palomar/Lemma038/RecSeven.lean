module

public import Lemma038.StablePlaneRuns

@[expose] public section

namespace AbelianFour.Stability.Recognition

variable {G : Type*} [AddCommGroup G] {S : Finset G} {a : G}

def Occupied (S : Finset G) (b x : G) : Prop := x ∈ S ∨ x+b ∈ S

private lemma forbid_color (ap : AbelianTriple.Free S)
    (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0)
    (z u : G) (i d : ℕ) (bounds : 1 ≤ d ∧ d ≤ 4)
    (x : z+i•a+u ∈ S) (y : z+(i+d)•a+u ∈ S) (w : z+(i+d+d)•a+u ∈ S) : False := by
  have e := (ap _ x _ y _ w (by simp only [add_nsmul]; abel)).1
  have e' : z+i•a = z+i•a+d•a := by
    simpa only [add_nsmul, add_assoc] using add_right_cancel e
  exact long d bounds.1 bounds.2 (add_left_cancel (e'.symm.trans (add_zero _).symm))

/-- Choose the unshifted color whenever possible, even at a full site. -/
lemma nine_occupied (ap : AbelianTriple.Free S)
    (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0) (b z : G) :
    ¬ ∀ i : ℕ, i ≤ 8 → Occupied S b (z+i•a) := by
  intro all
  obtain ⟨i,d,lo,hi,last,p,q⟩ := nine_colors (fun j => z+j•a ∈ S)
  by_cases h : z+i•a ∈ S
  · have m := p.mp h
    exact forbid_color ap long z 0 i d ⟨lo,hi⟩ (by rwa [add_zero]) (by rwa [add_zero])
      (by rw [add_zero]; exact q.mp m)
  have other (j : ℕ) (hj : j ≤ 8) (absent : z+j•a ∉ S) : z+j•a+b ∈ S :=
    Or.resolve_left (all j hj) absent
  have m : z+(i+d)•a ∉ S := fun y => h (p.mpr y)
  exact forbid_color ap long z b i d ⟨lo,hi⟩ (other _ (by omega) h)
    (other _ (by omega) m) (other _ last (fun y => m (q.mpr y)))

/-- A full site supplies either color at zero. The colors at 1,2,4
must alternate and that at 7 differs from the one at 1. -/
lemma seven_occupied (ap : AbelianTriple.Free S)
    (long : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → d•a ≠ 0)
    (b z : G) (f : z ∈ S) (g : z+b ∈ S) :
    ¬ ∀ i : ℕ, i ≤ 7 → Occupied S b (z+i•a) := by
  intro all
  let col (u : G) (i : ℕ) := z+i•a+u ∈ S
  have bad (u : G) (i d : ℕ) (bounds : 1 ≤ d ∧ d ≤ 4) :
      col u i → col u (i+d) → col u (i+d+d) → False :=
    forbid_color ap long z u i d bounds
  have impossible (u v : G) (u0 : col u 0) (v0 : col v 0) (u1 : col u 1)
      (live : ∀ i : ℕ, i ≤ 7 → col u i ∨ col v i) : False := by
    have v2 : col v 2 := (live 2 (by decide)).resolve_left (bad u 0 1 (by decide) u0 u1)
    have u4 : col u 4 := (live 4 (by decide)).resolve_right (bad v 0 2 (by decide) v0 v2)
    have v7 : col v 7 := (live 7 (by decide)).resolve_left (bad u 1 3 (by decide) u1 u4)
    rcases live 3 (by decide) with u3 | v3
    · have v6 : col v 6 := (live 6 (by decide)).resolve_left (bad u 0 3 (by decide) u0 u3)
      have v5 : col v 5 := (live 5 (by decide)).resolve_left (bad u 1 2 (by decide) u1 u3)
      exact bad v 5 1 (by decide) v5 v6 v7
    · have u6 : col u 6 := (live 6 (by decide)).resolve_right (bad v 0 3 (by decide) v0 v3)
      have v5 : col v 5 := (live 5 (by decide)).resolve_left
        (fun u5 => bad u 4 1 (by decide) u4 u5 u6)
      exact bad v 3 2 (by decide) v3 v5 v7
  have live (i : ℕ) (hi : i ≤ 7) : col 0 i ∨ col b i := by
    simpa only [col, add_zero, Occupied] using all i hi
  have f0 : col 0 0 := by simpa only [col, zero_nsmul, add_zero] using f
  have g0 : col b 0 := by simpa only [col, zero_nsmul, add_zero] using g
  rcases live 1 (by decide) with p | q
  · exact impossible 0 b f0 g0 p live
  · exact impossible b 0 g0 f0 q (fun i hi => (live i hi).symm)

end AbelianFour.Stability.Recognition
