module

public import Deletion019.CodeSound

@[expose] public section

namespace SharedD
open Finset Modular019
open Score27Pilot.E (W evalK disjoint same same_zero const_nonzero)

/-- Witnesses for contradictions to the exact scores. The verifier checks each use. -/
structure Rejects where
  overlap : List (ℕ × ℕ)
  triples : List (ℕ × ℕ × ℕ)
  short : List (ℕ × List ℕ)

def follows (T : List W) (r : W) (i j : ℕ) : Bool :=
  row T i j == (0,0,0) || same r (row T i j)

def compress (T : List W) (r : W) (v : ℕ) (keep : List ℕ) : Bool :=
  v < 6 && keep.length < 22 && (List.range 36).all fun i =>
    i/6 == v || i%6 == v || keep.contains i || keep.any (follows T r i)

def bad (T : List W) (C : Rejects) (r : W) : Bool :=
  (r.1 == 0 && r.2.1 == 0 && r.2.2 != 0 && r.2.2.natAbs ≤ 18) ||
  C.overlap.any (fun (i,j) => i<j && j<36 && !(disjoint i j) && follows T r i j) ||
  C.triples.any (fun (i,j,k) => i<j && j<k && k<36 && follows T r i j && follows T r i k) ||
  C.short.any (fun (v,keep) => compress T r v keep)

variable {K : Type} [Field K] {T : List W} {x y : K} {r : W}

theorem implied (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p)
    (hz : evalK K r x y = 0) (i j : ℕ) (h : follows T r i j = true) :
    val T x y i = val T x y j := by
  apply (row_zero T x y i j).mp
  simp only [follows,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with e|e
  · simp [e,evalK]
  · exact same_zero p hp e hz

variable [DecidableEq K]

theorem Sat.no_compression (H : Sat T x y) (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p)
    (hz : evalK K r x y = 0) (v : ℕ) (keep : List ℕ)
    (h : compress T r v keep = true) : False := by
  simp only [compress,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hv,hlen⟩,hcover⟩ := h
  have sub : reflections ((chart K T x y).erase (point T x y v)) ⊆
      keep.toFinset.image (val T x y) := by
    intro z hz'
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_reflections.mp hz'
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    rw [← image_points] at ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have li := mem_range.mp hi
    have lj := mem_range.mp hj
    have eq : (6*i+j)/6=i := by omega
    have rem : (6*i+j)%6=j := by omega
    have hi' : i ≠ v := fun he => ha' (congrArg _ he)
    have hj' : j ≠ v := fun he => hb' (congrArg _ he)
    have hm := hcover (6*i+j) (List.mem_range.mpr (by omega))
    simp only [eq,rem,Bool.or_eq_true,beq_iff_eq,hi',hj',false_or,List.contains_iff_mem,
      List.any_eq_true] at hm
    have hr : val T x y (6*i+j) ∈ keep.toFinset.image (val T x y) := by
      rcases hm with hmem|⟨k,hk,he⟩
      · exact mem_image_of_mem _ (List.mem_toFinset.mpr hmem)
      · exact mem_image.mpr ⟨k,List.mem_toFinset.mpr hk,(implied p hp hz _ _ he).symm⟩
    change 2*point T x y ((6*i+j)/6) - point T x y ((6*i+j)%6) ∈ _ at hr
    rwa [eq,rem] at hr
  have le : 22 ≤ keep.length := (H.heavy _ (point_mem hv)).trans
    ((card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le _)))
  exact hlen.not_ge le

theorem Sat.no_bad (H : Sat T x y) (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p)
    (hz : evalK K r x y = 0) {C : Rejects} (h : bad T C r = true) : False := by
  simp only [bad,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ((hc|⟨⟨i,j⟩,_,he⟩)|⟨⟨i,j,k⟩,_,he⟩)|⟨⟨v,keep⟩,_,he⟩
  · exact const_nonzero p hp hc hz
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at he
    obtain ⟨⟨⟨hij,hj⟩,hd⟩,hrow⟩ := he
    have hdis := (H.collision (hij.trans hj) hj hij.ne (implied p hp hz i j hrow)).1
    rw [hdis] at hd
    contradiction
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hij,hjk⟩,hk⟩,e⟩,f⟩ := he
    exact H.no_third (hij.trans (hjk.trans hk)) (hjk.trans hk) hk hij.ne
      (hij.trans hjk).ne hjk.ne (implied p hp hz _ _ e) (implied p hp hz _ _ f)
  · exact H.no_compression p hp hz v keep he

#print axioms implied
#print axioms Sat.no_compression
#print axioms Sat.no_bad
end SharedD
