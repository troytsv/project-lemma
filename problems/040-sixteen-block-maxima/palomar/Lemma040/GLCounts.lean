module

public import Lemma040.GLTight
public import Lemma040.GLView

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- Remove just the seven four-types and the connector. -/
def rest (A : Family) : Family := (A \ grid7).erase link

def a (k v : Nat) := (4*k-v)/3
def mCell (k v : Nat) := k-2*a k v
def hHub (k v : Nat) := 4*k-v-3*a k v

theorem rest_sub (A : Family) : rest A ⊆ A := fun _ hx =>
  (mem_sdiff.mp (mem_erase.mp hx).2).1

theorem Tight.trip (d : Tight k v A w) {X : Mask} (hx : X ∈ rest A) : Trip X := by
  obtain ⟨nl,e⟩ := mem_erase.mp hx
  obtain ⟨ha,hg⟩ := mem_sdiff.mp e
  exact ((d.forms X ha).resolve_left hg).resolve_left nl

theorem Tight.split (d : Tight k v A w) (f : Mask → Nat) :
    (∑ X ∈ A, f X) = (∑ X ∈ rest A, f X) + f link + ((∑ X ∈ spokes, f X) + f center) := by
  have hl : link ∈ A \ grid7 := mem_sdiff.mpr ⟨d.bridge,by decide⟩
  rw [rest,spokes,sum_erase_add _ _ hl,sum_erase_add _ _ cen,sum_sdiff (grid_in d.grid)]

theorem Tight.mass (d : Tight k v A w) :
    v = (∑ X ∈ rest A, w X) + w link + (6*a k v + w center) := by
  have e := d.split w
  have t : (∑ X ∈ spokes, w X) = (∑ _ ∈ spokes, a k v) := sum_congr rfl d.spoke
  rwa [d.wt.total,t,constant_sum,sp_card] at e

theorem Tight.one_load (d : Tight k v A w) {i : Nat} (hi : i ∈ range 16) :
    k = Weighted.load (rest A) w i + (if i ∈ link then w link else 0) +
      ((spokes.filter (fun S => i ∈ S)).card * a k v + (if i ∈ center then w center else 0)) := by
  have s := d.split (fun X => if i ∈ X then w X else 0)
  have b := d.full i hi
  have t : (∑ X ∈ spokes.filter (fun X => i ∈ X), w X) =
      (∑ _ ∈ spokes.filter (fun X => i ∈ X), a k v) :=
    sum_congr rfl (fun X hx => d.spoke X (mem_filter.mp hx).1)
  simp only [←sum_filter,t,constant_sum] at s
  exact b.symm.trans s

theorem region (T : Family) (w : Mask → Nat) (R : Mask) :
    (∑ i ∈ R, Weighted.load T w i) = ∑ X ∈ T, (X ∩ R).card * w X := by
  simp only [Weighted.load,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun X _ => ?_)
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,constant_sum]

theorem Tight.uniform (d : Tight k v A w) (i : Nat) (hi : i ∈ cells) :
    Weighted.load (rest A) w i + 2*a k v = k := by
  obtain ⟨p,q,r,s⟩ := (show ∀ j ∈ cells, j ∈ range 16 ∧ j ∉ link ∧ j ∉ center ∧
    (spokes.filter (fun X => j ∈ X)).card = 2 by decide) i hi
  simpa only [ite_eq_right q,ite_eq_right r,s,Nat.add_zero] using (d.one_load p).symm

theorem Tight.cell_eq (d : Tight k v A w) (i : Nat) (hi : i ∈ cells) :
    Weighted.load (rest A) w i = mCell k v := by
  have e := d.uniform i hi
  unfold mCell
  omega

theorem Tight.rest_mass (d : Tight k v A w) : (∑ X ∈ rest A, w X) = 3*mCell k v := by
  have left := sum_congr (s₁ := cells) (s₂ := cells) rfl (d.cell_eq)
  have right : (∑ X ∈ rest A, (X ∩ cells).card * w X) = ∑ X ∈ rest A, 3 * w X :=
    sum_congr rfl fun X hx => congrArg (fun n => n * w X) (d.trip hx).2.1
  rw [region,right,← mul_sum,constant_sum,show cells.card = 9 by decide] at left
  omega

theorem Tight.tag_load (d : Tight k v A w) (i : Nat) (hi : i ∈ tags) :
    Weighted.load (rest A) w i + w link = k := by
  obtain ⟨p,q,r,s⟩ := (show ∀ j ∈ tags, j ∈ range 16 ∧ j ∈ link ∧ j ∉ center ∧
    (spokes.filter (fun X => j ∈ X)).card = 0 by decide) i hi
  simpa only [ite_eq_left q,ite_eq_right r,s,Nat.zero_mul,Nat.add_zero] using (d.one_load p).symm

theorem Tight.tag_eq (d : Tight k v A w) (i : Nat) (hi : i ∈ tags) :
    Weighted.load (rest A) w i = mCell k v := by
  have left : (∑ j ∈ tags, Weighted.load (rest A) w j) = ∑ _ ∈ tags, (k-w link) := by
    refine sum_congr rfl fun j hj => ?_
    have := d.tag_load j hj
    omega
  have right : (∑ X ∈ rest A, (X ∩ tags).card * w X) = ∑ X ∈ rest A, w X := by
    refine sum_congr rfl fun X hx => ?_
    rw [show (X ∩ tags).card = 1 from (d.trip hx).2.2, Nat.one_mul]
  rw [region,right,d.rest_mass,constant_sum,show tags.card = 3 by decide] at left
  have := d.tag_load i hi
  omega

theorem Tight.hub_load (d : Tight k v A w) (i : Nat) (hi : i ∈ hubs) :
    Weighted.load (rest A) w i + w link + (3*a k v + w center) = k := by
  obtain ⟨p,q,r,s⟩ := (show ∀ j ∈ hubs, j ∈ range 16 ∧ j ∈ link ∧ j ∈ center ∧
    (spokes.filter (fun X => j ∈ X)).card = 3 by decide) i hi
  simpa only [ite_eq_left q,ite_eq_left r,s] using (d.one_load p).symm

theorem Tight.end_load (d : Tight k v A w) (i : Nat) (hi : i ∈ ends) :
    Weighted.load (rest A) w i + w center = k := by
  obtain ⟨p,q,r,s⟩ := (show ∀ j ∈ ends, j ∈ range 16 ∧ j ∉ link ∧ j ∈ center ∧
    (spokes.filter (fun X => j ∈ X)).card = 0 by decide) i hi
  simpa only [ite_eq_right q,ite_eq_left r,s,Nat.zero_mul,Nat.add_zero,Nat.zero_add] using (d.one_load p).symm

theorem Tight.stats (d : Tight k v A w) (eq : 4*v = 13*k + 4*a k v) :
    2*a k v + mCell k v = k ∧ w link = 2*a k v ∧
    4*w center + 4*a k v = k ∧ 4*hHub k v + 16*a k v = 3*k ∧ hHub k v ≤ 2 := by
  have b := d.mass
  have c := d.uniform 1 (by decide)
  have u := d.tag_load 13 (by decide)
  have x := d.wt.pos center (grid_in d.grid cen)
  rw [d.rest_mass] at b
  rw [d.cell_eq 1 (by decide)] at c
  rw [d.tag_eq 13 (by decide)] at u
  unfold hHub
  have e : a k v = (4*k-v)/3 := rfl
  omega

end Capacity16.Grid
