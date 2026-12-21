import CapExtend

/-! The loss at u has a budget of seven. If the two minority columns
meet once, all five majority outputs from u must be retained.
If they meet twice, at most one may be lost. -/
namespace Edge38
open Finset Seven Reflection019

theorem columns {A : Finset ℤ} {u v : ℤ} (bad : Threat A)
    (hu : u ∈ A) (hv : v ∈ A) (col : Colour A {u,v}) :
    1 ≤ (column A u ∩ column A v).card ∧
    ((column A u ∩ column A v).card ≤ 1 → Full A u v) ∧
    ((column A u ∩ column A v).card ≤ 2 → Almost A u v) := by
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
  let W := reflections A \ (U ∪ R)
  have hW : W.card + (U ∪ R).card = (reflections A).card := by
    unfold W
    exact card_sdiff_add_card_eq_card sub
  have val : R.card ≥ 31 := bad.hold u hu
  have full : (reflections A).card=38 := bad.hit
  have loss (x : ℤ) (hx : x ∈ A) (xu : x ≠ u) (xv : x ≠ v)
      (miss : ¬ Hit A u v x) : 2*u-x ∈ W := by
    refine mem_sdiff.mpr ⟨mem_reflections.mpr ⟨u,hu,x,hx,rfl⟩,?_⟩
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,y,hy,hya,e⟩ := colmem _ h
      have q := (col _ ha _ hu _ hya _ hx e).mp hy
      simp [xu,xv] at q
    obtain ⟨a,ha,b,hb,e⟩ := mem_reflections.mp h
    obtain ⟨au,aA⟩ := mem_erase.mp ha
    obtain ⟨bu,bA⟩ := mem_erase.mp hb
    have iff := col _ aA _ hu _ bA _ hx e
    exact miss ⟨a,aA,au,b,bA,bu,fun be => xv (by
      have hh := iff.mp (by simp [be])
      simpa [xu] using hh),e.symm⟩
  refine ⟨by omega,?_,?_⟩
  · intro one x hx xu xv
    by_contra nope
    have pos := card_pos.mpr ⟨_,loss x hx xu xv nope⟩
    omega
  · intro small x hx xu xv y hy yu yv ne
    by_contra! nope
    have thin : W.card ≤ 1 := by omega
    have eq := card_le_one.mp thin _ (loss x hx xu xv nope.1) _ (loss y hy yu yv nope.2)
    omega

/-- The two source pairs are either in the five-element class or meet
opposite ends of the minority pair. Both contacts have to be retained. -/
theorem matching {A : Finset ℤ} {u v d : ℤ} (bad : Threat A)
    (hu : u ∈ A) (hv : v ∈ A) (uv : u ≠ v) (equ : v=u+2*d) (syn : Sync A {u,v})
    (many : 2 ≤ (arrows A d).card) :
    (arrows A d).card = 2 ∧ ThinShape (A \ {u,v}) u v d := by
  let J := arrows A d
  let B := A \ {u,v}
  have size : B.card=5 := by
    have sub : ({u,v} : Finset ℤ) ⊆ A := insert_subset hu (singleton_subset_iff.mpr hv)
    unfold B
    rw [card_sdiff_of_subset sub,bad.n,card_pair uv]
  have info (x : ℤ) (hx : x ∈ J) : x ∈ A ∧ x+d ∈ A ∧ x ≠ u ∧ x+d ≠ v := by
    obtain ⟨hx,hxd⟩ := mem_filter.mp hx
    have mid (z : ℤ) (hz : z ∈ A) : z≠u+d := by
      intro e
      have := bad.ap u hu z hz v hv (by omega)
      omega
    exact ⟨hx,hxd,fun eq => mid _ hxd (by omega),fun eq => mid _ hx (by omega)⟩
  have low : 2 ≤ J.card := many
  by_cases same : ∃ x ∈ J, x ≠ v ∧ x+d ≠ u
  · obtain ⟨a,ha,av,adu⟩ := same
    obtain ⟨ha0,had,au,adv⟩ := info _ ha
    have first (x : ℤ) (hx : x ∈ J) : x ∈ B ∧ x+d ∈ B := by
      obtain ⟨hx0,hxd,xu,xdv⟩ := info _ hx
      have iff := (syn a ha0 (a+d) had x hx0 (x+d) hxd (by omega)).mp
        (by simp [au,av,adu,adv])
      have eqs : x=v ↔ x+d=u := by simpa [xu,xdv] using iff
      have xv : x ≠ v := by
        intro eq
        have := eqs.mp eq
        omega
      exact ⟨mem_sdiff.mpr ⟨hx0,by simp [xu,xv]⟩,
        mem_sdiff.mpr ⟨hxd,by simp [xdv,mt eqs.mpr xv]⟩⟩
    let K := J.image (fun a => a+d)
    have dis : Disjoint J K := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
      have := bad.ap _ (info y hy).1 _ (info y hy).2.1 _ (info _ hx).2.1 (by omega)
      omega
    have sub : J ∪ K ⊆ B := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (first x h).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact (first y hy).2
    have count : (J ∪ K).card=J.card+J.card := by
      rw [card_union_of_disjoint dis]
      have hi : Function.Injective (fun a : ℤ => a+d) := fun _ _ e => add_right_cancel e
      rw [show K = J.image (fun a => a+d) by rfl,card_image_of_injective _ hi]
    have le := card_le_card sub
    have two : J.card=2 := by omega
    have rest : (B \ (J ∪ K)).card=1 := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨w,hw⟩ := card_eq_one.mp rest
    obtain ⟨i,j,_,he⟩ := card_eq_two.mp two
    refine ⟨two,Or.inl ⟨i,j,w,?_⟩⟩
    change B = _
    have fill := sdiff_union_of_subset sub
    rw [hw,show K=J.image (fun a => a+d) by rfl,he] at fill
    rw [← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union,mem_image]
    grind
  · push Not at same
    have sub : J ⊆ {v,u-d} := by
      intro x hx
      by_cases e : x=v
      · simp [e]
      · have := same x hx e
        simp [show x=u-d by omega]
    have hcount : ({v,u-d} : Finset ℤ).card=2 := card_pair (by omega)
    have eq : J = {v,u-d} := eq_of_subset_of_card_le sub (hcount ▸ low)
    have hv' : v ∈ J := eq.symm ▸ (by simp : v ∈ ({v,u-d} : Finset ℤ))
    have hu' : u-d ∈ J := eq.symm ▸ (by simp : u-d ∈ ({v,u-d} : Finset ℤ))
    have out : ({u-d,v+d} : Finset ℤ) ⊆ B := by
      apply insert_subset
      · exact mem_sdiff.mpr ⟨(info _ hu').1,by simp only [mem_insert,mem_singleton]; omega⟩
      · exact singleton_subset_iff.mpr (mem_sdiff.mpr
          ⟨(info _ hv').2.1,by simp only [mem_insert,mem_singleton]; omega⟩)
    have rest : (B \ {u-d,v+d}).card=3 := by
      rw [card_sdiff_of_subset out,card_pair (by omega),size]
    obtain ⟨x,y,w,_,_,_,hw⟩ := card_eq_three.mp rest
    have fill := sdiff_union_of_subset out
    rw [hw] at fill
    refine ⟨by change J.card=2; rwa [eq],Or.inr ⟨x,y,w,?_⟩⟩
    change B = _
    rw [← fill]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto

theorem lonely {A : Finset ℤ} (bad : Threat A) {u : ℤ} (hu : u ∈ A)
    (col : Colour A {u}) : Full A u u := by
  let U := column A u
  let R := reflections (A.erase u)
  have sub : U ∪ R ⊆ reflections A := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_reflections.mpr ⟨_,ha,_,hu,rfl⟩
    · obtain ⟨a,ha,b,hb,e⟩ := mem_reflections.mp h
      exact mem_reflections.mpr ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,e⟩
  have target (w : ℤ) (hw : w ∈ U) (b : ℤ) (hb : b ∈ A)
      (a : ℤ) (ha : a ∈ A) (e : 2*a-b=w) : b=u := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_singleton.mp ((col _ ha _ hy _ hb _ hu e).mpr (mem_singleton_self _))
  have dis : Disjoint U R := by
    rw [disjoint_left]
    intro w hw hr
    obtain ⟨a,ha,b,hb,e⟩ := mem_reflections.mp hr
    exact (mem_erase.mp hb).1 (target _ hw b (mem_of_mem_erase hb) a (mem_of_mem_erase ha) e)
  have cover : U ∪ R=reflections A := by
    apply eq_of_subset_of_card_le sub
    have old : (reflections A).card=38 := bad.hit
    have one : U.card=7 := (column_size A _).trans bad.n
    have two : 31≤R.card := bad.hold u hu
    rw [card_union_of_disjoint dis]
    omega
  intro x hx xu _
  have hx' : 2*u-x ∈ U ∪ R := cover.symm ▸ mem_reflections.mpr ⟨u,hu,x,hx,rfl⟩
  have hit := (mem_union.mp hx').resolve_left fun h => xu (target _ h _ hx _ hu rfl)
  obtain ⟨a,ha,b,hb,e⟩ := mem_reflections.mp hit
  obtain ⟨au,aA⟩ := mem_erase.mp ha
  obtain ⟨bu,bA⟩ := mem_erase.mp hb
  exact ⟨_,aA,au,_,bA,bu,bu,e.symm⟩

end Edge38
