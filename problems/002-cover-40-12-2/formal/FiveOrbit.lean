import Incidence
import Mathlib.Data.Fintype.Powerset

namespace CoverForty.FiveOrbit
open Finset

abbrev Line := Fin 5
abbrev Pattern := Finset Line
abbrev Family := Finset Pattern

def patternOfMask (m : Nat) : Pattern :=
  univ.filter fun i => m.testBit i.val

def patterns : List Pattern := (List.range 32).map patternOfMask

def pairs : List Pattern := patterns.filter fun s => s.card = 2

theorem mem_patterns : ∀ s : Pattern, s ∈ patterns := by decide +kernel

theorem mem_pairs (s : Pattern) : s ∈ pairs ↔ s.card = 2 := by
  simp [pairs,mem_patterns]

/-- The possible nonsingleton columns are cliques partitioning the remaining pairs. -/
structure PairCover (F : Family) (remaining : List Pattern) : Prop where
  multi : ∀ s ∈ F, 2 ≤ s.card
  covers : ∀ e : Pattern, e.card = 2 → (e ∈ remaining ↔ ∃ s ∈ F, e ⊆ s)
  unique : ∀ e : Pattern, e.card = 2 → ∀ s ∈ F, ∀ t ∈ F, e ⊆ s → e ⊆ t → s = t

def allowed (s : Pattern) (remaining : List Pattern) : Bool :=
  pairs.all fun e => decide (e ⊆ s → e ∈ remaining)

/-- Choose the clique covering the first uncovered pair, and remove its pairs. -/
def enumerate : Nat → List Pattern → List Family
  | _, [] => [∅]
  | 0, _ :: _ => []
  | n + 1, e :: es =>
    (patterns.filter fun s => decide (e ⊆ s) && allowed s (e :: es)).flatMap fun s =>
      (enumerate n (es.filter fun f => decide (¬ f ⊆ s))).map (insert s)

theorem enumerate_complete {F : Family} {remaining : List Pattern} {fuel : Nat}
    (enough : remaining.length ≤ fuel) (onlyPairs : ∀ e ∈ remaining, e.card = 2)
    (h : PairCover F remaining) : F ∈ enumerate fuel remaining := by
  induction fuel generalizing F remaining with
  | zero =>
    have e : remaining = [] := List.length_eq_zero_iff.mp (by omega)
    subst remaining
    have empty : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨p,ps,pc⟩ := exists_subset_card_eq (h.multi s hs)
      exact List.not_mem_nil ((h.covers p pc).mpr ⟨s,hs,ps⟩)
    simp [enumerate,empty]
  | succ n ih =>
    cases remaining with
    | nil =>
      have empty : F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨p,ps,pc⟩ := exists_subset_card_eq (h.multi s hs)
        exact List.not_mem_nil ((h.covers p pc).mpr ⟨s,hs,ps⟩)
      simp [enumerate,empty]
    | cons e es =>
      have ep : e.card = 2 := onlyPairs e List.mem_cons_self
      obtain ⟨s,hs,hes⟩ := (h.covers e ep).mp List.mem_cons_self
      have all : allowed s (e :: es) = true := by
        simp only [allowed,List.all_eq_true,decide_eq_true_eq]
        intro f hf sub
        exact (h.covers f ((mem_pairs f).mp hf)).mpr ⟨s,hs,sub⟩
      have rest : PairCover (F.erase s) (es.filter fun f => decide (¬ f ⊆ s)) := by
        refine ⟨fun t ht => h.multi t (mem_of_mem_erase ht),?_,?_⟩
        · intro f fp
          constructor
          · intro hf
            obtain ⟨fl,fs⟩ := List.mem_filter.mp hf
            obtain ⟨t,ht,ft⟩ := (h.covers f fp).mp (List.mem_cons_of_mem _ fl)
            have ne : t ≠ s := fun eq => (of_decide_eq_true fs) (eq ▸ ft)
            exact ⟨t,mem_erase.mpr ⟨ne,ht⟩,ft⟩
          · rintro ⟨t,ht,ft⟩
            have notSub : ¬ f ⊆ s := fun fs =>
              (mem_erase.mp ht).1 (h.unique f fp t (mem_of_mem_erase ht) s hs ft fs)
            have fl := (h.covers f fp).mpr ⟨t,mem_of_mem_erase ht,ft⟩
            refine List.mem_filter.mpr ⟨?_,decide_eq_true notSub⟩
            rcases List.mem_cons.mp fl with eq | hf
            · exact False.elim (notSub (eq ▸ hes))
            · exact hf
        · intro f fp t ht u hu ft fu
          exact h.unique f fp t (mem_of_mem_erase ht) u (mem_of_mem_erase hu) ft fu
      have len : (es.filter fun f => decide (¬ f ⊆ s)).length ≤ n := by
        have le := List.length_filter_le (p := fun f => decide (¬ f ⊆ s)) es
        simp only [List.length_cons] at enough
        omega
      have smaller := ih len (fun f hf => onlyPairs f
          (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1)) rest
      simp only [enumerate,List.mem_flatMap]
      refine ⟨s,List.mem_filter.mpr ⟨mem_patterns s,by simp [hes,all]⟩,?_⟩
      exact List.mem_map.mpr ⟨F.erase s,smaller,insert_erase hs⟩

def catalogue : List Family := enumerate 10 pairs

theorem pairCover_mem_catalogue {F : Family} (h : PairCover F pairs) : F ∈ catalogue :=
  enumerate_complete (by decide +kernel) (fun e he => (mem_pairs e).mp he) h

#print axioms pairCover_mem_catalogue

abbrev Coord := Fin 15
abbrev Lines := Line → Finset Coord

def columnPattern (L : Lines) (c : Coord) : Pattern :=
  univ.filter fun i => c ∈ L i

@[simp] theorem mem_columnPattern (L : Lines) (c : Coord) (i : Line) :
    i ∈ columnPattern L c ↔ c ∈ L i := by simp [columnPattern]

def shared (L : Lines) : Family :=
  (univ.filter fun c => 2 ≤ (columnPattern L c).card).image (columnPattern L)

def representatives : List (Line → Nat) :=
  [![15,113,897,1170,7169], ![15,1170,113,897,7169], ![15,113,402,676,840],
   ![170,212,263,537,1121], ![170,263,212,537,1121], ![263,537,170,212,1121],
   ![195,269,534,1066,2097], ![269,534,195,1066,2097], ![269,2097,195,534,1066]]

def decode (R : Line → Nat) : Lines :=
  fun i => univ.filter fun c => (R i).testBit c.val

def markedPermutations : List (Equiv.Perm Line) :=
  let identity := Equiv.refl Line
  let markedSwap := Equiv.swap (0 : Line) 1
  let ab := Equiv.swap (2 : Line) 3
  let ac := Equiv.swap (2 : Line) 4
  let bc := Equiv.swap (3 : Line) 4
  [identity, markedSwap].flatMap fun σ =>
    [identity,ab,ac,bc,ab.trans bc,bc.trans ab].map (σ.trans ·)

theorem markedPermutations_marked : ∀ σ ∈ markedPermutations, ∀ l : Line,
    (σ l).val < 2 ↔ l.val < 2 := by decide +kernel

theorem representatives_valid : ∀ R ∈ representatives,
    (∀ i, (decode R i).card = 4) ∧
    ∀ i j, i ≠ j → (decode R i ∩ decode R j).card = 1 := by decide +kernel

theorem catalogue_length : catalogue.length = 32 := by decide +kernel

private def markedWitnessIndices : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(6,4),(2,4),(1,7),(1,4),(5,7),(6,1),(8,4),(4,7),(3,7),(7,4),(2,7),(0,7),(0,1),(2,5),(0,8),(8,6),(2,6),(3,5),(1,8),(9,6),(3,6),(3,0),(0,5),(2,8),(6,6),(0,6),(0,0),(1,0),(0,0)]

private def certificates : List (Family × (Nat × Nat)) :=
  catalogue.zip markedWitnessIndices

private theorem certificate_inputs : certificates.map Prod.fst = catalogue := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem certificates_valid : ∀ row ∈ certificates, (univ : Pattern) ∉ row.1 →
    row.2.1 < markedPermutations.length ∧ row.2.2 < representatives.length ∧
    row.1.map (Equiv.finsetCongr markedPermutations[row.2.1]!).toEmbedding =
      shared (decode representatives[row.2.2]!) := by decide +kernel

theorem marked_table_complete : ∀ F ∈ catalogue, (univ : Pattern) ∉ F →
    ∃ σ ∈ markedPermutations, ∃ R ∈ representatives,
      F.map (Equiv.finsetCongr σ).toEmbedding = shared (decode R) := by
  intro F hF hn
  rw [← certificate_inputs] at hF
  obtain ⟨⟨G,i,j⟩,hm,e⟩ := List.mem_map.mp hF
  change G = F at e
  subst G
  obtain ⟨hi,hj,h⟩ := certificates_valid _ hm hn
  refine ⟨markedPermutations[i],List.getElem_mem hi,representatives[j],List.getElem_mem hj,?_⟩
  simpa only [getElem!_pos,hi,hj] using h


private theorem shared_cover (L : Lines)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    PairCover (shared L) pairs := by
  have witness (i j : Line) (ne : i ≠ j) : ∃ c, L i ∩ L j = {c} :=
    card_eq_one.mp (linear i j ne)
  have facts (s : Pattern) (hs : s ∈ shared L) :
      ∃ c : Coord, 2 ≤ (columnPattern L c).card ∧ columnPattern L c = s := by
    simpa only [shared,mem_image,mem_filter,mem_univ,true_and] using hs
  refine ⟨?_,?_,?_⟩
  · intro s hs
    obtain ⟨c,sz,rfl⟩ := facts s hs
    exact sz
  · intro e card
    simp only [mem_pairs,card,true_iff]
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
    obtain ⟨c,hc⟩ := witness i j ne
    have h : c ∈ L i ∩ L j := hc ▸ mem_singleton_self c
    have sub : {i,j} ⊆ columnPattern L c := by
      simp [insert_subset_iff, (mem_inter.mp h).1, (mem_inter.mp h).2]
    have sz := card_le_card sub
    exact ⟨columnPattern L c,mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,by simpa [ne] using sz⟩),sub⟩
  · intro e card s hs t ht es et
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
    obtain ⟨r,_,rfl⟩ := facts s hs
    obtain ⟨c,_,rfl⟩ := facts t ht
    obtain ⟨a,ha⟩ := witness i j ne
    have rIn : r ∈ L i ∩ L j :=
      mem_inter.mpr ⟨(mem_columnPattern ..).mp (es (by simp)),
        (mem_columnPattern ..).mp (es (by simp))⟩
    have cIn : c ∈ L i ∩ L j :=
      mem_inter.mpr ⟨(mem_columnPattern ..).mp (et (by simp)),
        (mem_columnPattern ..).mp (et (by simp))⟩
    rw [ha,mem_singleton] at rIn cIn
    rw [rIn,cIn]

private theorem no_full_pattern (L : Lines) (size : ∀ i, (L i).card = 4)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    (univ : Pattern) ∉ shared L := by
  intro h
  obtain ⟨c,_,h⟩ := mem_image.mp h
  have occurs (i : Line) : c ∈ L i := (mem_columnPattern ..).mp (h ▸ mem_univ i)
  let tails := fun i => (L i).erase c
  have dis : (↑(univ : Finset Line) : Set Line).PairwiseDisjoint tails := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun d hi hj => ?_
    have common : L i ∩ L j = {c} := by
      obtain ⟨a,ha⟩ := card_eq_one.mp (linear i j ne)
      have inA : c ∈ ({a} : Finset Coord) := ha ▸ mem_inter.mpr ⟨occurs i,occurs j⟩
      rw [mem_singleton.mp inA,ha]
    have hd : d ∈ L i ∩ L j := mem_inter.mpr ⟨mem_of_mem_erase hi,mem_of_mem_erase hj⟩
    rw [common,mem_singleton] at hd
    exact (mem_erase.mp hi).1 hd
  have all := card_biUnion dis
  have count : ∀ i, (tails i).card = 3 := fun i => by
    simp [tails, card_erase_of_mem (occurs i),size]
  simp only [count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have sub : univ.biUnion tails ⊆ univ.erase c := by
    intro d hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ _⟩
  have ct := card_le_card sub
  have space : ((univ : Finset Coord).erase c).card = 14 := by simp
  omega

/-- The checkpoint table contains a representative for the shared columns
of every five-line incidence configuration, with the first two lines marked. -/
theorem shared_normalizes (L : Lines) (size : ∀ i, (L i).card = 4)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card = 1) :
    ∃ σ ∈ markedPermutations, ∃ R ∈ representatives,
      (shared L).map (Equiv.finsetCongr σ).toEmbedding = shared (decode R) :=
  marked_table_complete _ (pairCover_mem_catalogue (shared_cover L linear))
    (no_full_pattern L size linear)

#print axioms shared_normalizes

end CoverForty.FiveOrbit
