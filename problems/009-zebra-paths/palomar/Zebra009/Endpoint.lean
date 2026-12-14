module

public import Zebra009.CycleBound
public import Zebra009.Path

@[expose] public section

open scoped BigOperators

namespace Zebra

def active {h w : ℕ} (U : Finset (Cell h w)) : Finset (Option (Cell h w)) :=
  insert none (U.image some)

def restrictedAdj {h w : ℕ} (U : Finset (Cell h w)) (a b : Option (Cell h w)) : Prop :=
  a ∈ active U ∧ b ∈ active U ∧ augmented Move a b

instance {h w : ℕ} (U : Finset (Cell h w)) : DecidableRel (restrictedAdj U) :=
  fun a b => by unfold restrictedAdj; infer_instance

/-- Strict dual-capacity certificate on the board squares used by a path and its dummy. -/
structure CapacityCert {h w : ℕ} (U : Finset (Cell h w)) where
  c : ℕ
  y : Option (Cell h w) → ℤ
  z : Fin c → ℕ
  cuts : Fin c → Option (Cell h w) → Bool
  nontrivial : ∀ k, ∃ a ∈ active U, ∃ b ∈ active U, cuts k a ≠ cuts k b
  strict : capacity (restrictedAdj U) y z cuts <
    2 * (2 * (∑ v ∈ active U, y v) + 2 * (∑ k, (z k : ℤ)))

private theorem close_image {h w m : ℕ} (f : Fin m → Cell h w) :
    Finset.univ.image (close f) = active (Finset.univ.image f) := by
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    unfold close
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f _, Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩)
    · exact Finset.mem_insert_self _ _
  · intro hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_image.mpr ⟨(m : ZMod (m+1)),Finset.mem_univ _,close_none f⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(i.val : ZMod (m+1)),Finset.mem_univ _,close_some f i⟩

private theorem visited_card {h w m : ℕ} (f : Fin m → Cell h w)
    (hf : Function.Injective f) : (Finset.univ.image f).card = m := by
  rw [Finset.card_image_of_injective _ hf]
  simp

theorem no_path_of_cert {h w m : ℕ} {U : Finset (Cell h w)} (hlen : 2 ≤ m)
    (hcard : U.card = m) (cert : CapacityCert U) (f : Fin m → Cell h w)
    (hf : IsPath Move f) (hvis : ∀ i, f i ∈ U) : False := by
  have himage : Finset.univ.image f = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact hvis i
    · rw [visited_card f hf.1, hcard]
  have hrange : Finset.univ.image (close f) = active U := (close_image f).trans (congrArg active himage)
  have inside (i : ZMod (m+1)) : close f i ∈ active U := by
    rw [← hrange]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have onto (v) (hv : v ∈ active U) : ∃ i, close f i = v := by
    rw [← hrange] at hv
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact ⟨i,hi⟩
  have hcycles : ∀ i : ZMod (m+1), restrictedAdj U (close f i) (close f (i+1)) :=
    fun i => ⟨inside i, inside (i+1),close_adj (by omega) hf i⟩
  have hd : ∀ k, ∃ i j : ZMod (m+1), cert.cuts k (close f i) ≠ cert.cuts k (close f j) := by
    intro k
    obtain ⟨a,ha,b,hb,hab⟩ := cert.nontrivial k
    obtain ⟨i,rfl⟩ := onto a ha
    obtain ⟨j,rfl⟩ := onto b hb
    exact ⟨i,j,hab⟩
  have symm : ∀ ⦃a b⦄, restrictedAdj U a b → restrictedAdj U b a := by
    intro a b e
    exact ⟨e.2.1,e.1,aug_symm (fun {_ _} h => move_symm h) e.2.2⟩
  have bound := cycle_bound (m := m+1) (by omega) (restrictedAdj U) symm
    cert.y cert.z cert.cuts (close f) (close_inj hf.1) hcycles hd
  have hsum : (∑ i : ZMod (m+1), cert.y (close f i)) = ∑ v ∈ active U, cert.y v := by
    rw [← hrange, Finset.sum_image]
    exact fun _ _ _ _ e => close_inj hf.1 e
  rw [hsum] at bound
  exact (not_lt_of_ge bound) cert.strict

theorem no_full_path (h w : ℕ) (hlen : 2 ≤ h*w)
    (cert : CapacityCert (Finset.univ : Finset (Cell h w))) : ¬ HasZebraPath h w (h*w) := by
  rintro ⟨f,hf⟩
  exact no_path_of_cert hlen (by simp) cert f hf (fun _ => Finset.mem_univ _)

theorem no_one_short_path (h w : ℕ) (hlen : 3 ≤ h*w)
    (cert : ∀ missing : Cell h w, CapacityCert (Finset.univ.erase missing)) :
    ¬ HasZebraPath h w (h*w-1) := by
  rintro ⟨f,hf⟩
  let visited := Finset.univ.image f
  have hv : visited.card = h*w-1 := visited_card f hf.1
  have hnon : ∃ missing : Cell h w, missing ∉ visited := by
    by_contra! h
    have he : visited = Finset.univ := Finset.eq_univ_of_forall h
    rw [he] at hv
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hv
    omega
  obtain ⟨missing,hm⟩ := hnon
  have hc : (Finset.univ.erase missing).card = h*w-1 := by simp
  apply no_path_of_cert (by omega) hc (cert missing) f hf
  intro i
  exact Finset.mem_erase.mpr ⟨fun e => hm (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,e⟩),Finset.mem_univ _⟩

end Zebra
