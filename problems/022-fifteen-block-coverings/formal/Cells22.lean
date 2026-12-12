import Labels22

open Finset
namespace Stars15.Grid
open Inverse

theorem split_cell : ∀ b : Cell, cell b =
    (univ.image (line b.1)) ∪ ((univ.image extra).erase (extra b.2)) := by decide +kernel

namespace Naming
variable {z : Model} {c : Chart z} (n : Naming c)
def q (b : Cell) : Edge := (cell b).image n.σ

theorem q_inj : Function.Injective n.q := by
  intro b d eq
  have eq' : cell b = cell d := image_injective n.σ.injective eq
  exact Sum.inr.inj (distinct (.inr b) (.inr d) eq')

theorem q_size (b : Cell) : (n.q b).card = 5 := by
  rw [q,card_image_of_injective _ n.σ.injective,cell_size]

theorem split (h : Frame z) (b : Cell) :
    n.q b = (c.cls b.1).val ∪ (newSites z).erase (n.σ (extra b.2)) := by
  rw [q,split_cell,image_union,image_erase n.σ.injective,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (n.row b.1) (congrArg (fun s : Edge => s.erase _) (n.omits h))

theorem cover (h : Frame z) {p : Edge} (hp : p ∈ z.G) : ∃ b, n.q b = p := by
  obtain ⟨r,hr,x,hx,eq⟩ := h.grid p hp
  obtain ⟨i,hi⟩ := c.cls.surjective ⟨r,hr⟩
  rw [← n.omits h] at hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hx
  refine ⟨(i,j),?_⟩
  rw [n.split h,eq]
  dsimp only
  rw [hi,hj]

theorem oldPart (h : Frame z) (b : Cell) : n.q b ∩ old z = (c.cls b.1).val := by
  have sub : (c.cls b.1).val ⊆ old z := by
    rw [← n.row]
    exact image_subset_iff.mpr fun i _ => by rw [n.lines]; exact c.isOld _ _
  rw [n.split h]
  ext x
  constructor
  · intro hx
    obtain ⟨hx,ho⟩ := mem_inter.mp hx
    rcases mem_union.mp hx with left|right
    · exact left
    · exact ((mem_sdiff.mp (mem_erase.mp right).2).2 ho).elim
  · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx,sub hx⟩

theorem missing (b : Cell) (j : Fin 3) : n.σ (extra j) ∉ n.q b ↔ b.2 = j := by
  have iff : n.σ (extra j) ∈ n.q b ↔ extra j ∈ cell b := by
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_image.mp hx
      exact n.σ.injective eq ▸ hy
    · exact mem_image_of_mem _
  rw [iff,extra_cell,not_ne_iff]

end Naming
end Stars15.Grid
