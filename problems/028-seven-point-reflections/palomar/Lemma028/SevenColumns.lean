module

public import Lemma028.SevenCalls

@[expose] public section

namespace Seven
open Finset Reflection019

def column (A : Finset ℤ) (u : ℤ) := A.image (fun a => 2*a-u)

theorem column_size (A : Finset ℤ) (u : ℤ) : (column A u).card=A.card :=
  card_image_of_injective _ (by intro a b h; change 2*a-u=2*b-u at h; omega)

def Full (A : Finset ℤ) (u v : ℤ) : Prop :=
  ∀ x ∈ A, x ≠ u → x ≠ v →
    ∃ a ∈ A, a ≠ u ∧ ∃ b ∈ A, b ≠ u ∧ b ≠ v ∧ 2*u-x=2*a-b

/-- Count the union of both columns. This also counts a repeated value that
uses the erased point in opposite positions in its two representations. -/
theorem columns {A : Finset ℤ} {u v : ℤ} (bad : Bad A) (no : ¬Drop A)
    (hu : u ∈ A) (hv : v ∈ A) (col : Colour A {u,v}) :
    2 ≤ (column A u ∩ column A v).card ∧
    ((column A u ∩ column A v).card ≤ 2 → Full A u v) := by
  let U := column A u ∪ column A v
  let R := reflections (A.erase u)
  have mem (z : ℤ) (hz : z ∈ A) (x : ℤ) (hx : x ∈ column A z) :
      x ∈ reflections A := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_reflections.mpr ⟨_,ha,_,hz,rfl⟩
  have sub : U ∪ R ⊆ reflections A := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · exact (mem_union.mp h).elim (mem _ hu _) (mem _ hv _)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_reflections.mp h
      exact mem_reflections.mpr ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,rfl⟩
  have colmem (x : ℤ) (hx : x ∈ U) :
      ∃ a ∈ A, ∃ y ∈ ({u,v} : Finset ℤ), y ∈ A ∧ 2*a-y=x := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a,ha,u,by simp,hu,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a,ha,v,by simp,hv,rfl⟩
  have inter : U ∩ R ⊆ column (A.erase u) v := by
    intro w hw
    obtain ⟨a,ha,x,hx,hxa,ex⟩ := colmem w (mem_inter.mp hw).1
    obtain ⟨b,hb,y,hy,ey⟩ := mem_reflections.mp (mem_inter.mp hw).2
    have h := (col _ ha _ (mem_of_mem_erase hb) _ hxa _ (mem_of_mem_erase hy)
      (ex.trans ey.symm)).mp hx
    have e := (mem_insert.mp h).resolve_left (mem_erase.mp hy).1
    rw [mem_singleton] at e
    exact mem_image.mpr ⟨_,hb,e ▸ ey⟩
  have sum1 : U.card + (column A u ∩ column A v).card = 7+7 := by
    unfold U
    rw [card_union_add_card_inter,column_size,column_size,bad.n]
  have sum2 := card_union_add_card_inter U R
  have le := card_le_card inter
  rw [column_size,card_erase_of_mem hu,bad.n] at le
  have bound := card_le_card sub
  have no7 : (reflections A).card < R.card + 7 :=
    lt_of_not_ge (fun h => no ⟨u,hu,h⟩)
  refine ⟨by omega,?_⟩
  intro small x hx xu xv
  have eq : U ∪ R = reflections A := eq_of_subset_of_card_le sub (by omega)
  have out : 2*u-x ∉ U := by
    intro here
    obtain ⟨a,ha,y,hy,hya,e⟩ := colmem _ here
    have h := (col _ ha _ hu _ hya _ hx e).mp hy
    simp [xu,xv] at h
  have here : 2*u-x ∈ U ∪ R := by
    rw [eq]
    exact mem_reflections.mpr ⟨u,hu,x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,e⟩ := mem_reflections.mp ((mem_union.mp here).resolve_left out)
  obtain ⟨au,aA⟩ := mem_erase.mp ha
  obtain ⟨bu,bA⟩ := mem_erase.mp hb
  have iff := col _ aA _ hu _ bA _ hx e
  exact ⟨a,aA,au,b,bA,bu,fun be => xv (by
    have hh := iff.mp (by simp [be])
    simpa [xu] using hh),e.symm⟩

/-- Equal oriented differences simultaneously preserve or switch their colours. -/
def Sync (A E : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b-a=d-c →
    ((a ∈ E ↔ b ∈ E) ↔ (c ∈ E ↔ d ∈ E))

def arrows (A : Finset ℤ) (d : ℤ) := A.filter fun a => a+d ∈ A

theorem intersection {A : Finset ℤ} {u v d : ℤ} (e : v=u+2*d) :
    (column A u ∩ column A v).card = (arrows A d).card := by
  have eq : column A u ∩ column A v = column (arrows A d) u := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp h).1
      obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_inter.mp h).2
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by rwa [show a+d=b by omega]⟩,ea⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hm,hn⟩ := mem_filter.mp ha
      exact mem_inter.mpr ⟨mem_image.mpr ⟨a,hm,rfl⟩,mem_image.mpr ⟨a+d,hn,by omega⟩⟩
  rw [eq,column_size]

end Seven
