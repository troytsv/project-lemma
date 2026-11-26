import TenPencil
import PriceCertificate
import ElevenCore

/-! Kernel-checked coordinate permutations for the normalized ten-row completions. -/
namespace CoverForty.TenCatalogue

open Finset Incidence TenPencil PriceCertificate

private def wordOfNat (n : ℕ) (i : Fin 4) : Fin 3 := ⟨n / 3^i.val % 3, Nat.mod_lt _ (by decide)⟩

private def symbol (i : Fin 4) (a : Fin 3) : Block := ⟨1 + 3*i.val + a.val, by
  have := i.isLt
  have := a.isLt
  omega⟩

private def transversal (w : Word) : Finset Block := univ.image fun i => symbol i (w i)

private def template (S : Finset Word) : Finset (Finset Block) :=
  (univ.image fun i : Fin 4 => insert 0 (univ.image (symbol i))) ∪
    (insert (fun _ => 0) (insert secondStarter S)).image transversal

private abbrev Entry := Array ℕ × Bool × Array ℕ

-- A completion encoded in base three, the catalogue row, and the images of its block labels.
private def data : Array Entry := #[
  (#[16, 23, 35, 46], true, #[0, 10, 11, 12, 1, 3, 2, 4, 6, 5, 9, 7, 8, 13, 14]),
  (#[16, 23, 35, 58], false, #[0, 5, 6, 4, 7, 8, 9, 10, 11, 12, 1, 2, 3, 13, 14]),
  (#[16, 23, 35, 65], false, #[0, 3, 1, 2, 8, 7, 9, 10, 11, 12, 6, 4, 5, 13, 14]),
  (#[16, 23, 35, 78], false, #[0, 1, 3, 2, 6, 5, 4, 10, 11, 12, 8, 9, 7, 13, 14]),
  (#[16, 23, 46, 58], false, #[0, 2, 1, 3, 5, 4, 6, 10, 11, 12, 9, 7, 8, 13, 14]),
  (#[16, 23, 46, 65], false, #[0, 4, 5, 6, 8, 9, 7, 10, 11, 12, 2, 3, 1, 13, 14]),
  (#[16, 23, 46, 78], false, #[0, 1, 2, 3, 9, 8, 7, 10, 11, 12, 5, 6, 4, 13, 14]),
  (#[16, 23, 58, 65], false, #[0, 5, 4, 6, 8, 7, 9, 10, 12, 11, 2, 1, 3, 13, 14]),
  (#[16, 23, 58, 78], false, #[0, 1, 2, 3, 5, 6, 4, 10, 12, 11, 9, 8, 7, 13, 14]),
  (#[16, 23, 65, 78], false, #[0, 1, 3, 2, 8, 9, 7, 10, 12, 11, 6, 5, 4, 13, 14]),
  (#[16, 35, 46, 58], false, #[0, 2, 1, 3, 7, 8, 9, 11, 10, 12, 6, 5, 4, 13, 14]),
  (#[16, 35, 46, 65], false, #[0, 4, 6, 5, 8, 7, 9, 11, 10, 12, 1, 3, 2, 13, 14]),
  (#[16, 35, 46, 78], false, #[0, 1, 2, 3, 6, 4, 5, 11, 10, 12, 7, 9, 8, 13, 14]),
  (#[16, 35, 58, 65], true, #[0, 7, 8, 9, 1, 2, 3, 4, 6, 5, 12, 10, 11, 13, 14]),
  (#[16, 35, 58, 78], false, #[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 11, 12, 10, 13, 14]),
  (#[16, 35, 65, 78], false, #[0, 1, 3, 2, 6, 4, 5, 8, 7, 9, 10, 12, 11, 13, 14]),
  (#[16, 46, 58, 65], false, #[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 12, 11, 10, 13, 14]),
  (#[16, 46, 58, 78], true, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 12, 10, 11, 13, 14]),
  (#[16, 46, 65, 78], false, #[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 12, 10, 11, 13, 14]),
  (#[16, 58, 65, 78], false, #[0, 1, 2, 3, 8, 7, 9, 12, 10, 11, 4, 5, 6, 13, 14]),
  (#[17, 22, 34, 47], true, #[0, 10, 11, 12, 1, 2, 3, 4, 6, 5, 9, 7, 8, 13, 14]),
  (#[17, 22, 34, 59], false, #[0, 5, 6, 4, 7, 8, 9, 10, 11, 12, 1, 3, 2, 13, 14]),
  (#[17, 22, 34, 64], false, #[0, 2, 1, 3, 8, 7, 9, 10, 11, 12, 6, 4, 5, 13, 14]),
  (#[17, 22, 34, 78], false, #[0, 1, 2, 3, 6, 5, 4, 10, 11, 12, 8, 9, 7, 13, 14]),
  (#[17, 22, 47, 59], false, #[0, 3, 1, 2, 5, 4, 6, 10, 11, 12, 9, 7, 8, 13, 14]),
  (#[17, 22, 47, 64], false, #[0, 4, 5, 6, 8, 9, 7, 10, 11, 12, 3, 2, 1, 13, 14]),
  (#[17, 22, 47, 78], false, #[0, 1, 3, 2, 9, 8, 7, 10, 11, 12, 5, 6, 4, 13, 14]),
  (#[17, 22, 59, 64], false, #[0, 5, 4, 6, 8, 7, 9, 10, 12, 11, 3, 1, 2, 13, 14]),
  (#[17, 22, 59, 78], false, #[0, 1, 3, 2, 5, 6, 4, 10, 12, 11, 9, 8, 7, 13, 14]),
  (#[17, 22, 64, 78], false, #[0, 1, 2, 3, 8, 9, 7, 10, 12, 11, 6, 5, 4, 13, 14]),
  (#[17, 34, 47, 59], false, #[0, 3, 1, 2, 7, 8, 9, 11, 10, 12, 6, 5, 4, 13, 14]),
  (#[17, 34, 47, 64], false, #[0, 4, 6, 5, 8, 7, 9, 11, 10, 12, 1, 2, 3, 13, 14]),
  (#[17, 34, 47, 78], false, #[0, 1, 3, 2, 6, 4, 5, 11, 10, 12, 7, 9, 8, 13, 14]),
  (#[17, 34, 59, 64], true, #[0, 7, 8, 9, 1, 3, 2, 4, 6, 5, 12, 10, 11, 13, 14]),
  (#[17, 34, 59, 78], false, #[0, 1, 3, 2, 6, 5, 4, 7, 8, 9, 11, 12, 10, 13, 14]),
  (#[17, 34, 64, 78], false, #[0, 1, 2, 3, 6, 4, 5, 8, 7, 9, 10, 12, 11, 13, 14]),
  (#[17, 47, 59, 64], false, #[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 12, 11, 10, 13, 14]),
  (#[17, 47, 59, 78], true, #[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 12, 10, 11, 13, 14]),
  (#[17, 47, 64, 78], false, #[0, 1, 3, 2, 4, 6, 5, 8, 9, 7, 12, 10, 11, 13, 14]),
  (#[17, 59, 64, 78], false, #[0, 1, 3, 2, 8, 7, 9, 12, 10, 11, 4, 5, 6, 13, 14]),
  (#[22, 34, 47, 59], false, #[0, 5, 4, 6, 7, 9, 8, 11, 10, 12, 2, 3, 1, 13, 14]),
  (#[22, 34, 47, 64], false, #[0, 2, 1, 3, 4, 5, 6, 11, 10, 12, 9, 8, 7, 13, 14]),
  (#[22, 34, 47, 78], false, #[0, 1, 2, 3, 9, 7, 8, 11, 10, 12, 4, 6, 5, 13, 14]),
  (#[22, 34, 59, 64], false, #[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 12, 10, 11, 13, 14]),
  (#[22, 34, 59, 78], false, #[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 12, 11, 10, 13, 14]),
  (#[22, 34, 64, 78], true, #[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13, 14]),
  (#[22, 47, 59, 64], true, #[0, 4, 5, 6, 1, 2, 3, 7, 9, 8, 12, 10, 11, 13, 14]),
  (#[22, 47, 59, 78], false, #[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11, 12, 13, 14]),
  (#[22, 47, 64, 78], false, #[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 11, 10, 12, 13, 14]),
  (#[22, 59, 64, 78], false, #[0, 1, 2, 3, 5, 4, 6, 12, 10, 11, 7, 8, 9, 13, 14]),
  (#[23, 35, 46, 58], false, #[0, 5, 4, 6, 7, 9, 8, 11, 10, 12, 3, 2, 1, 13, 14]),
  (#[23, 35, 46, 65], false, #[0, 3, 1, 2, 4, 5, 6, 11, 10, 12, 9, 8, 7, 13, 14]),
  (#[23, 35, 46, 78], false, #[0, 1, 3, 2, 9, 7, 8, 11, 10, 12, 4, 6, 5, 13, 14]),
  (#[23, 35, 58, 65], false, #[0, 3, 1, 2, 5, 4, 6, 7, 8, 9, 12, 10, 11, 13, 14]),
  (#[23, 35, 58, 78], false, #[0, 1, 3, 2, 5, 6, 4, 7, 9, 8, 12, 11, 10, 13, 14]),
  (#[23, 35, 65, 78], true, #[0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13, 14]),
  (#[23, 46, 58, 65], true, #[0, 4, 5, 6, 1, 3, 2, 7, 9, 8, 12, 10, 11, 13, 14]),
  (#[23, 46, 58, 78], false, #[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11, 12, 13, 14]),
  (#[23, 46, 65, 78], false, #[0, 1, 3, 2, 4, 5, 6, 9, 8, 7, 11, 10, 12, 13, 14]),
  (#[23, 58, 65, 78], false, #[0, 1, 3, 2, 5, 4, 6, 12, 10, 11, 7, 8, 9, 13, 14]),
  (#[34, 47, 59, 64], false, #[0, 4, 5, 6, 7, 8, 9, 11, 12, 10, 2, 1, 3, 13, 14]),
  (#[34, 47, 59, 78], false, #[0, 1, 3, 2, 7, 9, 8, 11, 12, 10, 6, 4, 5, 13, 14]),
  (#[34, 47, 64, 78], false, #[0, 1, 2, 3, 4, 6, 5, 11, 12, 10, 9, 7, 8, 13, 14]),
  (#[34, 59, 64, 78], false, #[0, 1, 2, 3, 7, 8, 9, 12, 11, 10, 5, 4, 6, 13, 14]),
  (#[35, 46, 58, 65], false, #[0, 4, 5, 6, 7, 8, 9, 11, 12, 10, 3, 1, 2, 13, 14]),
  (#[35, 46, 58, 78], false, #[0, 1, 2, 3, 7, 9, 8, 11, 12, 10, 6, 4, 5, 13, 14]),
  (#[35, 46, 65, 78], false, #[0, 1, 3, 2, 4, 6, 5, 11, 12, 10, 9, 7, 8, 13, 14]),
  (#[35, 58, 65, 78], false, #[0, 1, 3, 2, 7, 8, 9, 12, 11, 10, 5, 4, 6, 13, 14]),
  (#[46, 58, 65, 78], false, #[0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 8, 7, 9, 13, 14]),
  (#[47, 59, 64, 78], false, #[0, 1, 3, 2, 4, 5, 6, 12, 11, 10, 8, 7, 9, 13, 14])]

private def completion (entry : Entry) : Finset Word :=
  entry.1.toList.toFinset.image wordOfNat

private def relabel (entry : Entry) (i : Block) : Block :=
  ⟨entry.2.2[i.val]! % 15, Nat.mod_lt _ (by decide)⟩

private def core (entry : Entry) (j : Fin 10) : Finset Block :=
  (if entry.2.1 then tenCore2 j else tenCore1 j).toFinset

private def valid (entry : Entry) : Prop :=
  (∀ i j, relabel entry i = relabel entry j → i = j) ∧
    (univ.image (fun j => (core entry j).image (relabel entry))) = template (completion entry)

private instance (entry : Entry) : Decidable (valid entry) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem data_valid : ∀ i : Fin 70, valid data[i.val]! := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem complete : starterCompletions = univ.image (fun i : Fin 70 => completion data[i.val]!) := by
  decide +kernel

#print axioms data_valid
#print axioms complete


private theorem template_transport {L : Fin 10 → Finset Block}
    (N : TernaryNormalization L) (zero : ∀ i, N.word 0 i = 0)
    (one : ∀ i, N.word 1 i = secondStarter i) :
    ∃ e : Equiv.Perm Block,
      (template (univ.image fun j : Fin 4 => N.word (j.addNat 2))).image
        (fun T => T.image e) = univ.image L := by
  classical
  let source : Unit ⊕ (Fin 4 × Fin 3) → Block :=
    Sum.elim (fun _ => 0) (fun p => symbol p.1 p.2)
  let target : Unit ⊕ (Fin 4 × Fin 3) → Block :=
    Sum.elim (fun _ => N.center) (fun p => N.symbol p.1 p.2)
  have sourceInj : Function.Injective source := by
    rintro (⟨⟩ | ⟨i,a⟩) (⟨⟩ | ⟨j,b⟩) h
    · rfl
    · have eq := congrArg Fin.val h
      change (0 : ℕ) = 1 + 3*j.val + b.val at eq
      omega
    · have eq := congrArg Fin.val h
      change 1 + 3*i.val + a.val = 0 at eq
      omega
    · have eq := congrArg Fin.val h
      change 1 + 3*i.val + a.val = 1 + 3*j.val + b.val at eq
      have ha := a.isLt
      have hb := b.isLt
      have ij : i = j := Fin.ext (by omega)
      have ab : a = b := Fin.ext (by omega)
      subst j
      subst b
      rfl
  have targetInj : Function.Injective target := by
    rintro (⟨⟩ | ⟨i,a⟩) (⟨⟩ | ⟨j,b⟩) h
    · rfl
    · exact False.elim (N.center_not_symbol j b h.symm)
    · exact False.elim (N.center_not_symbol i a h)
    · exact congrArg Sum.inr (@N.symbols_injective (i,a) (j,b) h)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair source target sourceInj targetInj
  have ec : e 0 = N.center := he (Sum.inl ())
  have es (i a) : e (symbol i a) = N.symbol i a := he (Sum.inr (i,a))
  have ep (i : Fin 4) :
      (insert 0 (univ.image (symbol i))).image e = L (N.pencilLine i) := by
    rw [image_insert, ec, image_image, N.pencil_eq]
    rw [show e ∘ symbol i = N.symbol i from funext (es i)]
  have ew (j : Fin 6) : (transversal (N.word j)).image e = L (N.outsideLine j) := by
    rw [transversal, image_image, N.outside_eq]
    rw [show e ∘ (fun i => symbol i (N.word j i)) =
      (fun i => N.symbol i (N.word j i)) from funext (fun i => es i (N.word j i))]
  have allWords : insert (fun _ => 0) (insert secondStarter
      (univ.image fun j : Fin 4 => N.word (j.addNat 2))) = univ.image N.word := by
    have cases : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ ∃ i : Fin 4, i.addNat 2 = j := by decide
    have zero' : N.word 0 = fun _ => 0 := funext zero
    have one' : N.word 1 = secondStarter := funext one
    ext w
    simp only [mem_insert, mem_image, mem_univ, true_and, ← zero', ← one']
    constructor
    · rintro (rfl | rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨i.addNat 2,rfl⟩
    · rintro ⟨j,rfl⟩
      rcases cases j with rfl | rfl | ⟨i,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i,rfl⟩)
  refine ⟨e, ?_⟩
  rw [template, allWords, image_union, image_image, image_image, image_image]
  ext T
  simp only [mem_union, mem_image, mem_univ, true_and, Function.comp_apply, ep, ew]
  constructor
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · exact ⟨N.pencilLine i,hi⟩
    · exact ⟨N.outsideLine j,hj⟩
  · rintro ⟨j,rfl⟩
    by_cases h : ∃ i, N.pencilLine i = j
    · obtain ⟨i,rfl⟩ := h
      exact Or.inl ⟨i,rfl⟩
    · have h' := not_not.mp (mt (N.line_partition j).mpr h)
      obtain ⟨i,rfl⟩ := h'
      exact Or.inr ⟨i,rfl⟩

private theorem core_injective (entry : Entry) : Function.Injective (core entry) := by
  have one : ∀ i j : Fin 10, (tenCore1 i).toFinset = (tenCore1 j).toFinset → i = j := by decide
  have two : ∀ i j : Fin 10, (tenCore2 i).toFinset = (tenCore2 j).toFinset → i = j := by decide
  intro i j eq
  cases h : entry.2.1
  · exact one i j (by simpa [core, h] using eq)
  · exact two i j (by simpa [core, h] using eq)

/-- An arbitrary linearly intersecting ten-type core with two physical copies of
each type is impossible in an admissible indexed cover. -/
theorem no_ten_doubled_linear_rows {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (slots : Fin 10 × Bool ↪ Point)
    (four : ∀ j, rank B (slots (j,false)) = 4)
    (linear : ∀ j k, j ≠ k → hits B (slots (j,false)) (slots (k,false)) = 1)
    (doubled : ∀ j, row B (slots (j,true)) = row B (slots (j,false))) : False := by
  classical
  let L (j : Fin 10) := row B (slots (j,false))
  obtain ⟨N,h0,h1,hS⟩ := normalization_in_starterCompletions (L := L) four linear
  obtain ⟨e, transport⟩ := template_transport N h0 h1
  rw [complete] at hS
  obtain ⟨i,_,entryEq⟩ := mem_image.mp hS
  let entry := data[i.val]!
  change completion entry = _ at entryEq
  obtain ⟨pinj, orbit⟩ := data_valid i
  let p : Equiv.Perm Block := Equiv.ofBijective (relabel entry)
    ⟨pinj, Finite.surjective_of_injective pinj⟩
  let f := p.trans e
  have aligned : (univ.image fun j => (core entry j).image f) = univ.image L := by
    rw [← transport, ← entryEq, ← orbit, image_image]
    apply image_congr
    intro j _
    change (core entry j).image f = ((core entry j).image (relabel entry)).image e
    rw [image_image]
    rfl
  have matchRow (j : Fin 10) : ∃ k, L k = (core entry j).image f := by
    have here := mem_image_of_mem (fun j => (core entry j).image f) (mem_univ j)
    rw [aligned] at here
    obtain ⟨k,_,hk⟩ := mem_image.mp here
    exact ⟨k,hk⟩
  choose k hk using matchRow
  have kinj : Function.Injective k := by
    intro i j eq
    apply core_injective entry
    have imageEq : (core entry i).image f = (core entry j).image f :=
      (hk i).symm.trans ((congrArg L eq).trans (hk j))
    exact (image_injective f.injective) imageEq
  let slots' : Fin 10 × Bool ↪ Point :=
    ⟨fun x => slots (k x.1,x.2), by
      intro x y h
      have eq := slots.injective h
      have lhs : k x.1 = k y.1 := @congrArg _ _ (k x.1,x.2) (k y.1,y.2) Prod.fst eq
      have rhs : x.2 = y.2 := @congrArg _ _ (k x.1,x.2) (k y.1,y.2) Prod.snd eq
      exact Prod.ext (kinj lhs) rhs⟩
  let D : Blocks := fun i => B (f i)
  have dcov : L14.CoversPairs D := by
    intro x y ne
    obtain ⟨j,hx,hy⟩ := cover x y ne
    exact ⟨f.symm j, by simpa [D] using hx, by simpa [D] using hy⟩
  have drows (j c) : row D (slots' (j,c)) = core entry j := by
    have eq : row B (slots' (j,c)) = (core entry j).image f := by
      cases c
      · exact hk j
      · exact (doubled (k j)).trans (hk j)
    ext i
    have mem : i ∈ row D (slots' (j,c)) ↔ f i ∈ row B (slots' (j,c)) := by simp [row,D]
    rw [mem, eq]
    simp [f.injective.eq_iff]
  cases h : entry.2.1
  · exact exclude_ten_core_one D (fun i => cap (f i)) dcov slots'
      (fun j c => by simpa [core, h] using drows j c)
  · exact exclude_ten_core_two D (fun i => cap (f i)) dcov slots'
      (fun j c => by simpa [core, h] using drows j c)

#print axioms no_ten_doubled_linear_rows

/-- The certified ten-case exclusion gives the applied bound for all indexed
admissible covers, with no normal form assumed in the statement. -/
theorem doubled_types_le_nine {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 9 := by
  classical
  by_contra! h
  obtain ⟨S, sub, count⟩ := exists_subset_card_eq
    (s := ElevenCore.doubledTypes B) (n := 10) (by omega)
  let e : Fin 10 ≃ S := (Fintype.equivFinOfCardEq (by simpa using count)).symm
  have rows (j : Fin 10) := ElevenCore.mem_doubledTypes.mp (sub (e j).property)
  choose p q ne hp hq using fun j => (rows j).2
  let point (j : Fin 10) (b : Bool) : Point := if b then q j else p j
  have same (j : Fin 10) (b : Bool) : row B (point j b) = (e j : Finset Block) := by
    cases b
    · exact hp j
    · exact hq j
  have pointInj : Function.Injective (fun jb : Fin 10 × Bool => point jb.1 jb.2) := by
    intro ⟨j,b⟩ ⟨k,c⟩ eq
    change point j b = point k c at eq
    have jk : j = k := e.injective (Subtype.ext
      ((same j b).symm.trans ((congrArg (row B) eq).trans (same k c))))
    subst k
    cases b <;> cases c <;> simp [point, ne, fun j => (ne j).symm] at eq ⊢
  let slots : Fin 10 × Bool ↪ Point := ⟨fun jb => point jb.1 jb.2, pointInj⟩
  have four (j : Fin 10) : rank B (p j) = 4 := by
    unfold rank
    rw [hp]
    exact (rows j).1
  apply no_ten_doubled_linear_rows cap cover slots four
  · intro j k different
    have rne : row B (p j) ≠ row B (p k) := by
      rw [hp,hp]
      intro eq
      exact different (e.injective (Subtype.ext eq))
    exact doubled_rank_four_linear cap cover (p j) (q j) (p k) (q k)
      (four j) (four k) (ne j) (ne k) ((hq j).trans (hp j).symm)
      ((hq k).trans (hp k).symm) rne
  · exact fun j => (hq j).trans (hp j).symm

#print axioms doubled_types_le_nine

end CoverForty.TenCatalogue
