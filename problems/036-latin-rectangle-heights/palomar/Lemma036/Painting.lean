module

public import Lemma036.Color
public import Lemma036.Capacity

@[expose] public section

open Finset
namespace LatinGrid

variable {k n b : ℕ}

/-- From collision-free column readings to the positions in the original problem. -/
theorem realize_bins (hkn : k < n) (bin : Fin n → Fin b) (D : Fin k → Fin n → Fin b)
    (rows : ∀ i d, (univ.filter (fun x => D i x = d)).card =
      (univ.filter (fun p => bin p = d)).card)
    (cap : ∀ d x, (univ.filter (fun i => D i x = d)).card ≤
      (univ.filter (fun p => bin p = d)).card) :
    ∃ R : LatinRectangle.Rectangle k n, ∀ i x, bin (R.pos i x) = D i x := by
  let S d i := univ.filter (fun x => D i x = d)
  let T d := univ.filter (fun p => bin p = d)
  have col (d : Fin b) : ∃ e : (i : Fin k) → (↥(T d) ≃ ↥(S d i)),
      ∀ p, Function.Injective (fun i => (e i p).val) := by
    have hc (x) : (univ.filter (fun i => x ∈ S d i)).card ≤ (T d).card := by
      simpa only [S,mem_filter,mem_univ,true_and] using cap d x
    obtain ⟨f,hf⟩ := colorBin hkn (S d) (fun i => rows i d) hc
    let t : ↥(T d) ≃ Fin (T d).card := Finset.equivFin (T d)
    exact ⟨fun i => t.trans (f i),fun p => hf (t p)⟩
  choose e he using col
  let pick (p : Fin n) : ↥(T (bin p)) := ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let atCol (i : Fin k) (p : Fin n) := (e (bin p) i (pick p)).val
  have law (i : Fin k) (p : Fin n) : D i (atCol i p) = bin p :=
    (mem_filter.mp (e (bin p) i (pick p)).property).2
  have row (i : Fin k) : Function.Injective (atCol i) := by
    intro p q h
    have eq : bin p = bin q := (law i p).symm.trans ((congrArg (D i) h).trans (law i q))
    let wp : ↥(T (bin q)) := ⟨p,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
    have ep (d : Fin b) (hd : bin p = d) :
        atCol i p = (e d i ⟨p,mem_filter.mpr ⟨mem_univ _,hd⟩⟩).val := by subst d; rfl
    have hh : e (bin q) i wp = e (bin q) i (pick q) := by
      apply Subtype.ext
      exact (ep _ eq).symm.trans h
    exact congrArg Subtype.val ((e (bin q) i).injective hh)
  let L (i : Fin k) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (row i))
  have inv (i : Fin k) (x : Fin n) : atCol i ((L i).symm x) = x :=
    (L i).apply_symm_apply x
  have distinct (x : Fin n) : Function.Injective (fun i => (L i).symm x) := by
    intro i j h
    change (L i).symm x = (L j).symm x at h
    have hi := inv i x
    rw [h] at hi
    exact he _ (pick ((L j).symm x)) (hi.trans (inv j x).symm)
  refine ⟨⟨fun i => (L i).symm,distinct⟩,?_⟩
  intro i x
  have hh := law i ((L i).symm x)
  rw [inv] at hh
  exact hh.symm

theorem Strip.paint {w : ℕ} (g : Strip n w) (hkn : k < n) (P : Layout k n)
    (ω : Fin k → Coin w) (h : ¬g.overflow P ω) :
    ∃ R : LatinRectangle.Rectangle k n, ∀ i x, g.base (R.pos i x) = g.land (ω i) (P i x) := by
  apply realize_bins hkn g.base (fun i x => g.land (ω i) (P i x))
  · exact fun i d => (g.assign_card d (ω i) (P i)).trans (g.fiber_card d).symm
  · exact fun d x => (g.capacity P ω h d x).trans_eq (g.fiber_card d).symm

end LatinGrid
