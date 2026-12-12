import Mills018.Completion.Transition
import Finish47

/- Physical applications of the sharp fifteen-block bound.
   Empty and repeated blocks are permitted in indexed families.
   The covering number uses blocks of size exactly k. -/

open Finset
open Stars15.Inverse
namespace PairRows
open Mills018.Threshold.End27

def loss (k : ℕ) : ℕ :=
  if k % 16 ∈ ({1,7,8} : Finset ℕ) then 2 else
  if k % 16 ∈ ({0,4,6,9,10} : Finset ℕ) then 0 else 1

/- Memberships from a reweighting of the 2010 de Heer and Muir
C(55,16,2) example in Daniel Gordon's La Jolla Coverings Repository
v1.2.1, doi:10.5281/zenodo.24119701, CC BY 4.0.
The remainder multiplicities give the stated losses modulo sixteen. -/

private def sites : Fin 14 → List ℕ := ![[0,5,6,7],
  [1,5,8,9],
  [3,7,8,10],
  [3,6,9,12],
  [2,7,9,13],
  [1,6,10,11,13],
  [0,8,11,12,13],
  [0,1,2,3,14],
  [4,7,9,11,14],
  [2,5,10,12,14],
  [2,4,6,8,15],
  [0,9,10,15],
  [1,7,12,15],
  [3,4,5,13,15]]
private def step : Fin 14 → ℕ := ![3,3,3,3,1,5,5,5,6,5,5,3,3,5]
private def row : Fin 16 → Fin 14 → ℕ := ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  ![1,1,0,0,0,0,0,1,1,0,1,0,0,0],
  ![1,1,1,1,0,1,1,1,1,1,0,0,0,0],
  ![1,1,1,1,0,1,1,1,1,1,1,1,1,1],
  ![1,1,1,1,0,2,1,1,2,1,1,1,1,2],
  ![1,1,1,1,0,2,2,2,2,2,2,1,1,2],
  ![2,1,2,1,0,2,2,2,2,2,2,1,1,2],
  ![2,2,2,2,0,2,2,2,3,2,2,1,1,2],
  ![2,2,2,2,1,3,3,3,3,3,2,1,1,2],
  ![2,2,2,2,1,3,3,3,3,3,3,2,2,3],
  ![2,2,2,2,1,4,3,3,4,3,3,2,2,3],
  ![2,2,2,2,0,4,4,4,4,4,4,2,2,4],
  ![3,2,3,2,1,4,4,4,4,4,4,2,2,4],
  ![3,3,3,3,0,4,4,4,5,4,4,3,3,4],
  ![3,3,3,3,1,5,5,5,5,5,4,2,2,4]]
private def rowLoad (w : Fin 14 → ℕ) (i : Fin 16) :=
  ∑ j ∈ univ.filter (fun j => i.val ∈ sites j), w j

set_option maxHeartbeats 3000000 in
private theorem meet : ∀ j l : Fin 14, ∃ i : Fin 16,
    i.val ∈ sites j ∧ i.val ∈ sites l := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem step_ok : (∑ j, step j) = 55 ∧ ∀ i, rowLoad step i ≤ 16 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem remainder_ok : ∀ r : Fin 16, 55*r.val/16 = (∑ j, row r j) + loss r.val ∧
    ∀ i, rowLoad (row r) i ≤ r.val := by
  decide +kernel

private theorem obtain_weights (k : ℕ) :
    ∃ w : Fin 14 → ℕ, 55*k/16 ≤ (∑ j, w j)+loss k ∧ ∀ i, rowLoad w i ≤ k := by
  let r : Fin 16 := ⟨k%16,by omega⟩
  have e : r.val = k%16 := rfl
  refine ⟨fun j => (k/16)*step j+row r j,?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,step_ok.1]
    have h := (remainder_ok r).1
    have eq : loss r.val = loss k := by simp only [loss, e, Nat.mod_mod]
    rw [eq, e] at h
    omega
  · intro i
    have a := Nat.mul_le_mul_left (k/16) (step_ok.2 i)
    have b := (remainder_ok r).2 i
    unfold rowLoad at *
    rw [sum_add_distrib,← mul_sum]
    omega

theorem feasible16 (k v : ℕ) (bound : v+loss k ≤ 55*k/16) :
    ∃ B : Fin 16 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      (∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) := by
  obtain ⟨w,count,cap⟩ := obtain_weights k
  let X := Σ j : Fin 14, Fin (w j)
  have card : Fintype.card X = ∑ j, w j := by
    simp only [X,Fintype.card_sigma,Fintype.card_fin]
  let e : X ≃ Fin (∑ j, w j) := Fintype.equivFinOfCardEq card
  let f : Fin v ↪ X := (Fin.castLEEmb (show v ≤ ∑ j, w j by omega)).trans e.symm.toEmbedding
  let part (i : Fin 16) := (univ.filter fun j => i.val ∈ sites j).sigma
    (fun j => (univ : Finset (Fin (w j))))
  let B (i : Fin 16) := univ.filter fun x => f x ∈ part i
  refine ⟨B, ?_, ?_⟩
  · intro i
    have s : (B i).map f ⊆ part i := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
      exact (mem_filter.mp hx).2
    have a := card_le_card s
    rw [card_map,card_sigma] at a
    simp only [card_univ,Fintype.card_fin] at a
    exact a.trans (cap i)
  · intro x y _
    obtain ⟨i, hx, hy⟩ := meet (f x).1 (f y).1
    refine ⟨i, mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,mem_univ _⟩
    · exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,mem_univ _⟩

/-- Exact-size blocks covering every pair of distinct points. -/
def admissible47 (v k : ℕ) : Set ℕ :=
  {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i}

private def feasible (k v n : ℕ) : Prop :=
  ∃ B : Fin n → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

private theorem restrict {v k n b : ℕ} (kv : k ≤ v) (vn : v ≤ n) (h : feasible k n b) :
    b ∈ admissible47 v k := by
  obtain ⟨B,sz,cover⟩ := h
  let f : Fin v ↪ Fin n := Fin.castLEEmb vn
  let R (i : Fin b) := univ.filter fun x => f x ∈ B i
  have bound (i) : (R i).card ≤ k := by
    have sub : (R i).map f ⊆ B i := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (mem_filter.mp hx).2
    have h := card_le_card sub
    rw [card_map] at h
    exact h.trans (sz i)
  have enough : k ≤ Fintype.card (Fin v) := by simpa using kv
  choose D incl eq using fun i => (R i).exists_superset_card_eq (bound i) enough
  refine ⟨D,eq,?_⟩
  intro x y ne
  obtain ⟨i,hx,hy⟩ := cover (f x) (f y) (f.injective.ne ne)
  exact ⟨i,incl i (mem_filter.mpr ⟨mem_univ x,hx⟩),incl i (mem_filter.mpr ⟨mem_univ y,hy⟩)⟩

private theorem pad {k v n : ℕ} (design : feasible k v n) (hn : n ≤ 15) : feasible k v 15 := by
  obtain ⟨B,cap,cov⟩ := design
  let C (i : Fin 15) : Finset (Fin v) := if h : i.val < n then B ⟨i.val,h⟩ else ∅
  refine ⟨C,?_,?_⟩
  · intro i
    unfold C
    split
    · apply cap
    · simp
  · intro x y ne
    obtain ⟨i,hx,hy⟩ := cov x y ne
    refine ⟨⟨i.val,by omega⟩,?_⟩
    simpa only [C,dite_eq_left i.isLt] using And.intro hx hy

theorem multiples (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (admissible47 (55*n) (16*n)) 16 := by
  have nz : loss (16*n) = 0 := by
    have m : 16*n % 16 = 0 := by omega
    rw [loss, m]
    decide
  have high := feasible16 (16*n) (55*n) (by rw [nz]; omega)
  refine ⟨restrict (by omega : 16*n ≤ 55*n) le_rfl high, ?_⟩
  rintro b ⟨B,c,p⟩
  by_contra! small
  obtain ⟨F,d,q⟩ := pad (k := 16*n) ⟨B,fun i => (c i).le,p⟩ (by omega)
  have := Stars15.Inverse.maximum _ _ (by omega : 2 ≤ 55*n) (by omega : 0 < 16*n) F d q
  omega

private theorem exact_count (k v : ℕ) (hk : 27 ≤ k) (lo : 13*k < 4*v)
    (hi : v + loss k ≤ 55*k/16) :
    IsLeast (admissible47 v k)
      (if v ≤ Mills018.target k then 14 else if v ≤ target k then 15 else 16) := by
  by_cases first : v ≤ Mills018.target k
  · have up : 3*v ≤ 10*k := by unfold Mills018.target at first; omega
    simpa only [ite_eq_left first, admissible47] using transition (by omega : 13 ≤ k) lo up
  rw [ite_eq_right first]
  have best := Stars15.Envelope.maximum47 k hk
  split_ifs with second
  · refine ⟨restrict (by omega : k ≤ v) second best.1,?_⟩
    rintro b ⟨B,sz,pairs⟩
    by_contra! few
    exact first ((maximum_7 (by omega : 7 ≤ k)).2 ⟨b,by omega,B,fun i => (sz i).le,pairs⟩)
  · refine ⟨restrict (by omega : k ≤ v) le_rfl (feasible16 k v hi),?_⟩
    rintro b ⟨B,sz,pairs⟩
    by_contra! few
    have fifteen : feasible k v 15 := pad ⟨B,fun i => (sz i).le,pairs⟩ (by omega : b ≤ 15)
    exact second (best.2 fifteen)

/-- The right endpoint is supplied by the sixteen-block construction.
    It need not be the largest order admitting sixteen blocks. -/
theorem band47 (k v b : ℕ) (hk : 27 ≤ k) (lo : 13*k < 4*v)
    (hi : v + loss k ≤ 55*k/16) :
    IsLeast (admissible47 v k) b ↔
      b = (if v ≤ Mills018.target k then 14 else if v ≤ target k then 15 else 16) := by
  have best := exact_count k v hk lo hi
  exact ⟨fun h => h.unique best,fun h => h.symm ▸ best⟩

/-- At capacity 27 the fractional ceiling still permits 91 points.
    The exact maximum is 90, and the next point raises the minimum. -/
theorem boundary27 :
    27*27/8 = (91 : ℕ) ∧ target 27 = 90 ∧
    IsLeast (admissible47 90 27) 15 ∧ IsLeast (admissible47 91 27) 16 := by
  exact ⟨by decide,by decide,
    (band47 27 90 15 le_rfl (by decide) (by decide)).mpr (by decide),
    (band47 27 91 16 le_rfl (by decide) (by decide)).mpr (by decide)⟩

end PairRows

/- Common-centre stars, following Boyadzhiyska, Lang, Lo and Molloy,
   Simultaneous edge-colourings, Observation 2.2 and Lemmas 2.6–2.7.
   Each edge is an unordered pair of vertices. Edges shared between stars
   have one colour. Colours of sets outside the union never enter a test. -/

namespace Spokes15

abbrev Edge (n : ℕ) := Finset (Option (Fin n))

def spoke {n : ℕ} (x : Fin n) : Edge n := {none, some x}

theorem spoke_injective (n : ℕ) : Function.Injective (@spoke n) := by
  intro x y h
  have hx : some x ∈ spoke x := by simp [spoke]
  rw [h] at hx
  simpa [spoke] using hx

variable {m n c v k : ℕ}

def stars (S : Fin m → Finset (Edge n)) : Prop :=
  (∀ i, ∀ e ∈ S i, ∃ x : Fin n, e = spoke x) ∧
    (∀ x : Fin n, ∃ i, spoke x ∈ S i)

def proper (S : Fin m → Finset (Edge n)) (f : Edge n → Fin c) : Prop :=
  ∀ i, ∀ e ∈ S i, ∀ g ∈ S i, e ≠ g → (e ∩ g).Nonempty → f e ≠ f g

/-- On a nonempty union, a colouring extends arbitrarily to nonedges.
    The empty union also accepts the empty palette. -/
def palettes (S : Fin m → Finset (Edge n)) : Set ℕ :=
  {r | (∀ i, S i = ∅) ∨ ∃ f : Edge n → Fin r, proper S f}

theorem minimum_exists (S : Fin m → Finset (Edge n)) :
    ∃ r, IsLeast (palettes S) r := by
  classical
  have h : ∃ r, r ∈ palettes S := by
    refine ⟨_, Or.inr ⟨Fintype.equivFin (Edge n), ?_⟩⟩
    exact fun _ _ _ _ _ ne _ => (Fintype.equivFin (Edge n)).injective.ne ne
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hr => Nat.find_min' h hr⟩

/-- If two palette entries never occur together, identification removes a colour.
    The comparison includes colourings with unused entries. -/
theorem joint (S : Fin m → Finset (Edge n)) (f : Edge n → Fin v)
    (ok : proper S f) (best : IsLeast (palettes S) v) (x y : Fin v) (xy : x ≠ y) :
    ∃ i, ∃ e ∈ S i, ∃ g ∈ S i, e ≠ g ∧ f e = x ∧ f g = y := by
  classical
  by_contra missing
  let C := (univ : Finset (Fin v)).erase y
  let collapse : Fin v → ↥C := fun z =>
    ⟨if z = y then x else z, by
      by_cases h : z = y
      · simp [C, h, xy]
      · simp [C, h]⟩
  let number := Fintype.equivFin ↥C
  have small : proper S (fun e => number (collapse (f e))) := by
    intro i e he g hg ne incident same
    have tie := congrArg Subtype.val (number.injective same)
    change (if f e = y then x else f e) = (if f g = y then x else f g) at tie
    by_cases a : f e = y
    · rw [ite_eq_left a] at tie
      by_cases b : f g = y
      · exact ok i e he g hg ne incident (a.trans b.symm)
      · rw [ite_eq_right b] at tie
        exact missing ⟨i,g,hg,e,he,ne.symm,tie.symm,a⟩
    · rw [ite_eq_right a] at tie
      by_cases b : f g = y
      · rw [ite_eq_left b] at tie
        exact missing ⟨i,e,he,g,hg,ne,tie,b⟩
      · rw [ite_eq_right b] at tie
        exact ok i e he g hg ne incident tie
  have bound : v ≤ Fintype.card ↥C := best.2 (Or.inr ⟨_, small⟩)
  have pos := y.isLt
  simp [C] at bound
  omega

theorem used (S : Fin m → Finset (Edge n)) (f : Edge n → Fin v)
    (ok : proper S f) (best : IsLeast (palettes S) v) :
    ∀ x : Fin v, ∃ i, ∃ e ∈ S i, f e = x := by
  intro x
  by_cases hv : 2 ≤ v
  case neg =>
    by_contra miss
    have empty : ∀ i, S i = ∅ := by
      intro i
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact miss ⟨i,e,he,Fin.ext (by omega)⟩
    have hzero : v ≤ 0 := best.2 (Or.inl empty)
    have hx := x.isLt
    omega
  let : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr hv
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨i,e,h,_,_,_,hfe,_⟩ := joint S f ok best x y hy.symm
  exact ⟨i,e,h,hfe⟩

def spectrum (m k : ℕ) : Set ℕ :=
  {r | ∃ n : ℕ, ∃ S : Fin m → Finset (Edge n),
    stars S ∧ (∀ i, (S i).card ≤ k) ∧ IsLeast (palettes S) r}

theorem equivalent (m k v : ℕ) (hv : 2 ≤ v) :
    v ∈ spectrum m k ↔
    ∃ B : Fin m → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  classical
  constructor
  · rintro ⟨n,S,_,cap,best⟩
    have live : ¬ ∀ i, S i = ∅ := by
      intro h
      have : v ≤ 0 := best.2 (Or.inl h)
      omega
    obtain ⟨f,ok⟩ := Or.resolve_left best.1 live
    refine ⟨fun i => (S i).image f,fun i => card_image_le.trans (cap i),?_⟩
    intro x y xy
    obtain ⟨i,e,he,g,hg,_,fe,fg⟩ := joint S f ok best x y xy
    exact ⟨i,mem_image.mpr ⟨e,he,fe⟩,mem_image.mpr ⟨g,hg,fg⟩⟩
  · rintro ⟨B,cap,pairs⟩
    let : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr hv
    let S (i : Fin m) := (B i).image spoke
    refine ⟨v,S,⟨?_,?_⟩,fun i => card_image_le.trans (cap i),?_,?_⟩
    · intro i e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact ⟨x,rfl⟩
    · intro x
      obtain ⟨y,hy⟩ := exists_ne x
      obtain ⟨i,hx,_⟩ := pairs x y hy.symm
      exact ⟨i,mem_image.mpr ⟨x,hx,rfl⟩⟩
    · let f := Function.invFun (@spoke v)
      have left : Function.LeftInverse f (@spoke v) :=
        Function.leftInverse_invFun (spoke_injective v)
      refine Or.inr ⟨f,?_⟩
      intro i e he g hg ne _ same
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,rfl⟩ := mem_image.mp hg
      exact ne (congrArg spoke ((left x).symm.trans (same.trans (left y))))
    · intro c hc
      have live : ¬ ∀ i, S i = ∅ := by
        intro h
        obtain ⟨x,y,ne⟩ := exists_pair_ne (Fin v)
        obtain ⟨i,hx,_⟩ := pairs x y ne
        have mem : spoke x ∈ S i := mem_image.mpr ⟨x,hx,rfl⟩
        rw [h i] at mem
        exact notMem_empty _ mem
      obtain ⟨f,ok⟩ := Or.resolve_left hc live
      have inj : Function.Injective (fun x : Fin v => f (spoke x)) := by
        intro x y same
        by_contra ne
        obtain ⟨i,hx,hy⟩ := pairs x y ne
        have meet : (spoke x ∩ spoke y).Nonempty := ⟨none,by simp [spoke]⟩
        exact ok i _ (mem_image.mpr ⟨x,hx,rfl⟩) _ (mem_image.mpr ⟨y,hy,rfl⟩)
          ((spoke_injective v).ne ne) meet same
      simpa using Fintype.card_le_of_injective _ inj

/-- Greatest minimum palette size among fifteen finite common-centre stars. -/
theorem maximum47 (k : ℕ) (hk : 27 ≤ k) :
    IsGreatest (spectrum 15 k) (target k) := by
  have h := Stars15.Envelope.maximum47 k hk
  have two : 2 ≤ target k := by unfold target; omega
  refine ⟨(equivalent 15 k _ two).mpr h.1,?_⟩
  intro v hv
  by_cases hv2 : 2 ≤ v
  · exact h.2 ((equivalent 15 k v hv2).mp hv)
  · omega

end Spokes15

namespace Stars15.Envelope

/-- Theorem 3 for the original positive support, with no bound on its size. -/
theorem four_types (s : Family) (w : Edge → ℝ)
    (meet : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (positive : ∀ p ∈ s, 0 < w p)
    (capacity : ∀ x : Site, load s w x ≤ 93/4)
    (mass : 78 ≤ ∑ p ∈ s, w p) :
    (s.filter fun p => p.card = 4).card ≤ 9 :=
  lift original_rule sparse_rule s w meet positive capacity mass

end Stars15.Envelope
