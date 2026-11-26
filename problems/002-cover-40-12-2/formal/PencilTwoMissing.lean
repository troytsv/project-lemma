import PencilWordDistances

namespace CoverForty.PencilRows
open Finset Incidence

private def agreements (w v : Word) : Nat :=
  (univ.filter fun j => w j = v j).card

private def compatible (w v : Word) : Bool :=
  let n := (List.finRange 4).countP fun j => w j == v j
  n == 1 || n == 2

private theorem compatible_iff (w v : Word) :
    compatible w v = true ↔ agreements w v = 1 ∨ agreements w v = 2 := by
  have count : (List.finRange 4).countP (fun j => w j == v j) = agreements w v := by
    unfold agreements
    have h := (List.nodup_finRange 4).filter (fun j => w j == v j)
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup h]
    congr 1
    ext j
    simp
  simp [compatible,count]

private def candidates : List Word :=
  (List.finRange 2).flatMap fun a =>
    (List.finRange 2).flatMap fun b =>
      (List.finRange 3).flatMap fun c =>
        (List.finRange 3).map fun d => ![a.castLE (by decide),b.castLE (by decide),c,d]

private theorem mem_candidates (w : Word) (h₀ : w 0 ≠ 2) (h₁ : w 1 ≠ 2) :
    w ∈ candidates := by
  have small (v : Fin 3) (h : v ≠ 2) : v.val < 2 := by
    fin_cases v <;> simp_all
  let a : Fin 2 := ⟨(w 0).val,small _ h₀⟩
  let b : Fin 2 := ⟨(w 1).val,small _ h₁⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange a,List.mem_flatMap.mpr ⟨b,List.mem_finRange b,?_⟩⟩
  refine List.mem_flatMap.mpr ⟨w 2,List.mem_finRange _,List.mem_map.mpr ⟨w 3,List.mem_finRange _,?_⟩⟩
  funext j
  fin_cases j <;> rfl

private def search : Nat → Nat → List Word → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, n + 1, w :: ws =>
    search fuel n (ws.filter (compatible w)) || search fuel (n + 1) ws

private theorem search_complete (fuel n : Nat) (pool : List Word) (W : Finset Word)
    (fuelOK : pool.length ≤ fuel) (large : n ≤ W.card)
    (inside : ∀ w ∈ W, w ∈ pool)
    (pair : ∀ w ∈ W, ∀ v ∈ W, w ≠ v → compatible w v = true) :
    search fuel n pool = true := by
  classical
  induction fuel generalizing n pool W with
  | zero =>
    have nil : pool = [] := List.length_eq_zero_iff.mp (by omega)
    have empty : W = ∅ := eq_empty_iff_forall_notMem.mpr (by simp [nil] at inside; exact inside)
    have : n = 0 := by simpa [empty] using large
    simp [search,this]
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases pool with
      | nil =>
        have empty : W = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using inside)
        simp [empty] at large
      | cons w ws =>
        have wsOK : ws.length ≤ fuel := by simpa using fuelOK
        simp only [search,Bool.or_eq_true]
        by_cases hw : w ∈ W
        · left
          have enough : n ≤ (W.erase w).card := by rw [card_erase_of_mem hw]; omega
          apply ih n (ws.filter (compatible w)) (W.erase w)
            ((List.length_filter_le ..).trans wsOK) enough
          · intro v hv
            obtain ⟨ne,hv⟩ := mem_erase.mp hv
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (inside v hv)).resolve_left ne,
              pair w hw v hv ne.symm⟩
          · intro v hv u hu ne
            exact pair v (mem_of_mem_erase hv) u (mem_of_mem_erase hu) ne
        · right
          exact ih _ _ W wsOK large
            (fun v hv => (List.mem_cons.mp (inside v hv)).resolve_left (fun eq => hw (eq ▸ hv))) pair

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem no_eight : search candidates.length 8 candidates = false := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seven_exists : search candidates.length 7 candidates = true := by decide +kernel

/-- Omitting one symbol on each of two distinct rays limits the exterior family to seven. -/
theorem pencil_two_missing_bound {B : Blocks} (cap : ∀ k, (B k).card ≤ 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ k, row B (anch k) = ray k)
    {i j : Fin 4} (ne : i ≠ j) (a b : Fin 3)
    (missI : ∀ w ∈ lowWords B, w i ≠ a) (missJ : ∀ w ∈ lowWords B, w j ≠ b) :
    (lowWords B).card ≤ 7 := by
  classical
  let τ := Equiv.swap (0 : Fin 4) i
  have τj : τ j ≠ 0 := by
    intro h
    exact ne (τ.injective ((Equiv.swap_apply_right 0 i).trans h.symm))
  let σ := (Equiv.swap 1 (τ j)).trans τ
  have σ₀ : σ 0 = i := by
    change τ ((Equiv.swap 1 (τ j)) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm τj)]
    exact Equiv.swap_apply_left 0 i
  have σ₁ : σ 1 = j := by
    change τ ((Equiv.swap 1 (τ j)) 1) = j
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self 0 i j
  let relabel (w : Word) (k : Fin 4) :=
    Equiv.swap (if k = 0 then a else b) 2 (w (σ k))
  have agree (w v : Word) : agreements (relabel w) (relabel v) = agreements w v := by
    unfold agreements
    rw [← card_map (f := σ.toEmbedding)]
    congr 1
    ext k
    constructor
    · intro hk
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hk
      exact mem_filter.mpr ⟨mem_univ _,(Equiv.swap _ _).injective (mem_filter.mp hl).2⟩
    · intro hk
      exact mem_map.mpr ⟨σ.symm k,mem_filter.mpr ⟨mem_univ _,by
        simp only [relabel,Equiv.apply_symm_apply]
        rw [(mem_filter.mp hk).2]⟩,σ.apply_symm_apply k⟩
  have injective : Function.Injective relabel := by
    intro w v h
    funext k
    have h' := (Equiv.swap (if σ.symm k = 0 then a else b) 2).injective (congrFun h (σ.symm k))
    simpa only [Equiv.apply_symm_apply] using h'
  let W := (lowWords B).image relabel
  have Wcard : W.card = (lowWords B).card := card_image_of_injective _ injective
  by_contra! large
  have accepted := search_complete candidates.length 8 candidates W le_rfl (by omega)
    (by
      intro u hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      apply mem_candidates
      · intro h
        have eq : Equiv.swap a 2 (w i) = 2 := by simpa [relabel,σ₀] using h
        exact missI w hw ((Equiv.swap a 2).injective (eq.trans (Equiv.swap_apply_left a 2).symm))
      · have h₁ : (1 : Fin 4) ≠ 0 := by decide
        intro h
        have eq : Equiv.swap b 2 (w j) = 2 := by simpa [relabel,h₁,σ₁] using h
        exact missJ w hw ((Equiv.swap b 2).injective (eq.trans (Equiv.swap_apply_left b 2).symm)))
    (by
      intro u hu v hv uv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      rw [compatible_iff,agree]
      exact pencil_word_agreements cap cov anch ar hw hz (fun eq => uv (congrArg relabel eq)))
  exact Bool.noConfusion (no_eight.symm.trans accepted)

#print axioms pencil_two_missing_bound
end CoverForty.PencilRows
