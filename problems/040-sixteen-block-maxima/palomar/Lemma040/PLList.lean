module

public import Lemma040.PLTurn
public import Lemma040.HSTransport

@[expose] public section

namespace Prefix16
open Heavy16 Finset Cov
set_option autoImplicit false
set_option maxHeartbeats 950000

/-- The original mask at the given numeric entry. Row order is unrestricted. -/
def original (e : Equiv.Perm Nat) (a : Nat) : Mask := (cells a).image e.symm

variable {A : List Nat} {e : Equiv.Perm Nat} {F : Family}

theorem recover {S : Mask} {a : Nat} (given : cells a = S.image e) :
    original e a = S := by
  rw [original,given,image_image,e.symm_comp_self,image_id]

theorem read_mem (row : send e F = fam A) {a : Nat} (ha : a ∈ A) :
    original e a ∈ F := by
  have h : cells a ∈ send e F := by rw [row]; exact member.mpr ⟨a,ha,rfl⟩
  obtain ⟨S,hs,eq⟩ := mem_image.mp h
  exact (recover eq.symm).symm ▸ hs

theorem back_set (row : send e F = fam A) : (A.map (original e)).toFinset = F := by
  ext S
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact read_mem row ha
  · intro hs
    have mem : S.image e ∈ fam A := row ▸ mem_image_of_mem (fun R : Mask => R.image e) hs
    obtain ⟨a,ha,eq⟩ := member.mp mem
    exact ⟨a,ha,recover eq⟩

theorem back_nodup (e : Equiv.Perm Nat) (nd : (A.map cells).Nodup) :
    (A.map (original e)).Nodup := by
  have inj : Function.Injective (fun S : Mask => S.image e.symm) := image_injective e.symm.injective
  have p := nd.map inj
  rw [List.map_map] at p
  exact p

theorem row_length (row : send e F = fam A) (nd : (A.map cells).Nodup) :
    A.length = F.card := by
  have eq := congrArg Finset.card (back_set row)
  rwa [List.toFinset_card_of_nodup (back_nodup e nd),List.length_map] at eq

/-- The counted list after pulling back is exactly the original set, once per mask. -/
theorem read_sum (row : send e F = fam A) (nd : (A.map cells).Nodup) (v : Weight) :
    (A.map (fun a => v (original e a))).sum = ∑ S ∈ F, v S := by
  rw [← back_set row,List.sum_toFinset v (back_nodup e nd),List.map_map]
  rfl

theorem read_entry {a b : Nat}
    (h : (original e a ∩ original e b).Nonempty) :
    (coeff a b : ℝ) = contact (original e a) (original e b) := by
  unfold original at *
  rw [transport_contacts]
  rw [← image_inter _ _ e.symm.injective] at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,_⟩ := mem_image.mp hi
  exact real_entry a b ⟨j,hj⟩

/-- Convert each matrix row on the actual list, including its diagonal.
    A disjoint pair would give truncated coefficient zero instead of minus one. -/
theorem read_row (row : send e F = fam A) (nd : (A.map cells).Nodup)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty) (v : Weight) {a : Nat} (ha : a ∈ A) :
    (A.map (fun b => (coeff a b : ℝ) * v (original e b))).sum =
      ∑ T ∈ F, contact (original e a) T * v T := by
  rw [← read_sum row nd (fun T => contact (original e a) T * v T)]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  rw [read_entry (meet _ (read_mem row ha) _ (read_mem row hb))]

end Prefix16
