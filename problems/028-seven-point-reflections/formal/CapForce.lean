import CapDemand
import CapNodes

namespace Edge38
open Finset Seven Reflection019

def Hit (A : Finset ℤ) (u v x : ℤ) :=
  ∃ a ∈ A, a ≠ u ∧ ∃ b ∈ A, b ≠ u ∧ b ≠ v ∧ 2*u-x=2*a-b

def Almost (A : Finset ℤ) (u v : ℤ) :=
  ∀ x ∈ A, x ≠ u → x ≠ v → ∀ y ∈ A, y ≠ u → y ≠ v → x ≠ y →
  Hit A u v x ∨ Hit A u v y

def Guard (A : Finset ℤ) (m : ℕ) (H : List ℤ) : Prop :=
  if m=0 then True else if m=1 then Split A else
    ∀ u ∈ H, ∀ v ∈ H, (m=2 ∨ u≠v) →
      (if m=4 then Almost A u v else Full A u v)

theorem Split.image {A : Finset ℤ} (h : Split A) (t : ℤ) {d : ℤ} (hd : d ≠ 0) :
    Split (A.image (affine t d)) := by

  obtain ⟨E,sub,col,cap⟩ := h
  have fi := affine_injective t hd
  refine ⟨E.image (affine t d),image_mono _ sub,?_,by
    rwa [card_image_of_injective _ fi]⟩
  intro a ha b hb c hc e he h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  rw [affine_reflection,affine_reflection] at h
  have mem (x : ℤ) : affine t d x ∈ E.image (affine t d) ↔ x ∈ E := by
    rw [mem_image]
    simp only [fi.eq_iff,exists_eq_right]
  rw [mem,mem]
  exact col _ hx _ hy _ hu _ hv (fi h)


theorem Hit.image {A : Finset ℤ} {u v x : ℤ} (h : Hit A u v x) {d : ℤ} (hd : d≠0) :
    Hit (A.image (affine 0 d)) (affine 0 d u) (affine 0 d v) (affine 0 d x) := by
  obtain ⟨a,ha,au,b,hb,bu,bv,e⟩ := h
  have fi := affine_injective 0 hd
  refine ⟨_,mem_image_of_mem _ ha,fi.ne au,_,mem_image_of_mem _ hb,fi.ne bu,fi.ne bv,?_⟩
  rw [affine_reflection,affine_reflection,e]

theorem Guard.scale {A : Finset ℤ} {H : List ℤ} {m : ℕ} (h : Guard A m H) {d : ℤ} (hd : d≠0) :
    Guard (A.image (affine 0 d)) m (H.map (affine 0 d)) := by
  by_cases p : m=0
  · simp [Guard,p]
  by_cases q : m=1
  · simp [Guard,q] at h ⊢
    exact h.image 0 hd
  simp only [Guard,ite_eq_right p,ite_eq_right q] at h ⊢
  intro u hu v hv valid
  obtain ⟨u,hu0,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,hv0,rfl⟩ := List.mem_map.mp hv
  have go := h _ hu0 _ hv0 (valid.imp_right fun r e => r (congrArg _ e))
  by_cases b : m=4
  · rw [ite_eq_left b] at go ⊢
    intro x hx xu xv y hy yu yv ne
    obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy0,rfl⟩ := mem_image.mp hy
    exact (go _ hx0 (ne_of_apply_ne _ xu) (ne_of_apply_ne _ xv)
      _ hy0 (ne_of_apply_ne _ yu) (ne_of_apply_ne _ yv) (ne_of_apply_ne _ ne)).imp
      (fun z => z.image hd) (fun z => z.image hd)
  · rw [ite_eq_right b] at go ⊢
    intro x hx xu xv
    obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
    exact Hit.image (go _ hx0 (ne_of_apply_ne _ xu) (ne_of_apply_ne _ xv)) hd
end Edge38

namespace Route38
open Route7 Seven Finset Reflection019 Edge38

def Protected (S : Region) : Prop := ∀ t p, Threat (labels S.1 t p) →
    Guard (labels S.1 t p) S.2 ((S.1.map (ev t p)).take (front S.2)) → False

private theorem survive {T : Chart} {u v x : V} {t : ℤ} {p : V}
    (live : Hit (labels T t p) (ev t p u) (ev t p v) (ev t p x)) :
    ∃ r ∈ possible T u v x, dot p r=0 := by
  obtain ⟨a,ha,au,b,hb,bu,bv,e⟩ := live
  obtain ⟨i,hi,rfl⟩ := recover ha
  obtain ⟨j,hj,rfl⟩ := recover hb
  have n1 : i≠u := fun h => au (congrArg _ h)
  have n2 : j≠u := fun h => bu (congrArg _ h)
  have n3 : j≠v := fun h => bv (congrArg _ h)
  refine ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [n1]⟩,
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp [n2,n3]⟩,rfl⟩⟩,?_⟩
  simp only [Route7.refl,dot_minus,dot_times]
  unfold ev at e
  omega

theorem force {S : Region} {t : ℤ} {p : V} (size : S.1.length=7)
    (h : Threat (labels S.1 t p))
    (hr : Guard (labels S.1 t p) S.2 ((S.1.map (ev t p)).take (front S.2)))
    (r : Rule) (gate : admitRule S r = true) :
    ∃ z ∈ required S r, z ≠ O ∧ dot p z = 0 := by
  cases r with
  | colour F =>
    simp only [admitRule,Bool.and_eq_true,beq_iff_eq] at gate
    have sp : Split (labels S.1 t p) := by simpa [Guard,gate.1] using hr
    exact rows_forced size h sp gate.2
  | ask u v x y =>
    simp only [admitRule,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,
      Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at gate
    obtain ⟨⟨⟨⟨⟨lo,hu⟩,hv⟩,uv⟩,rx⟩,ry⟩ := gate
    have mem (w : V) (hw : w ∈ S.1.take (front S.2)) :
        ev t p w ∈ (S.1.map (ev t p)).take (front S.2) := by
      rw [← List.map_take]
      exact List.mem_map_of_mem hw
    have neq {x y : V} (hx : x ∈ S.1) (hy : y ∈ S.1) (ne : x≠y) :
        ev t p x ≠ ev t p y := fun he => ne
      (injective size h (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) he)
    have uu := List.mem_of_mem_take hu
    have vv := List.mem_of_mem_take hv
    rw [Guard,ite_eq_right (by omega : S.2≠0),ite_eq_right (by omega : S.2≠1)] at hr
    have useH := hr _ (mem u hu) _ (mem v hv) (uv.imp_right (neq uu vv))
    have info {w : V} (rw : pending S.1 u v w=true) :
        w ∈ S.1 ∧ ev t p w ∈ labels S.1 t p ∧ ev t p w ≠ ev t p u ∧
        ev t p w ≠ ev t p v ∧ O ∉ possible S.1 u v w := by
      simp only [pending,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at rw
      obtain ⟨⟨⟨hw,wu⟩,wv⟩,n⟩ := rw
      exact ⟨hw,List.mem_toFinset.mpr (List.mem_map_of_mem hw),neq hw uu wu,neq hw vv wv,by simpa using n⟩
    obtain ⟨ix,hx,xu,xv,nx⟩ := info rx
    have left (ok : Hit (labels S.1 t p) (ev t p u) (ev t p v) (ev t p x)) :
        ∃ z ∈ required S (.ask u v x y), z ≠ O ∧ dot p z = 0 := by
      obtain ⟨z,hz,e⟩ := survive ok
      exact ⟨z,List.mem_append_left _ hz,fun eq => nx (eq ▸ hz),e⟩
    split at useH
    · rename_i eq
      obtain ⟨xy,my⟩ := ry.resolve_left (not_ne_iff.mpr eq)
      obtain ⟨iy,hy,yu,yv,ny⟩ := info my
      rcases useH _ hx xu xv _ hy yu yv (neq ix iy xy) with hit | hit
      · exact left hit
      obtain ⟨z,hz,e⟩ := survive hit
      exact ⟨z,List.mem_append_right _ (by simpa [eq] using hz),fun a => ny (a ▸ hz),e⟩
    · exact left (useH _ hx xu xv)

end Route38
