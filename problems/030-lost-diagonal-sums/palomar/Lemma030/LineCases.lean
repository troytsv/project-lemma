module

public import Lemma030.Forced

@[expose] public section

/-! The ten relevant one-parameter sets, as actual residue sets. -/
namespace Reflection
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma a4_set (t : ZMod p) : points a4 t = {0,1,3,t} := by
  simp [points,a4,atParam,image_insert]

lemma b4_set (t : ZMod p) : points b4 t = {0,1,t,t+2} := by
  simp [points,b4,atParam,image_insert,add_comm]

lemma a5_set (t : ZMod p) : points a5 t = {0,1,3,4,t} := by
  simp [points,a5,atParam,image_insert]

lemma b5_set (t : ZMod p) : points b5 t = {0,1,3,-2,t} := by
  simp [points,b5,atParam,image_insert]

lemma c5_set (t : ZMod p) : points c5 t = {0,1,3,t,t+1} := by
  simp [points,c5,atParam,image_insert,add_comm]

lemma d5_set (t : ZMod p) : points d5 t = {0,1,3,t,t+2} := by
  simp [points,d5,atParam,image_insert,add_comm]

lemma a6_set (t : ZMod p) : points a6 t = {0,1,3,4,t,t+2} := by
  simp [points,a6,atParam,image_insert,add_comm]

lemma b6_set (t : ZMod p) : points b6 t = {0,1,3,-2,t,t+1} := by
  simp [points,b6,atParam,image_insert,add_comm]

lemma c6_set (t : ZMod p) : points c6 t = {0,1,3,t,t+1,t+3} := by
  simp [points,c6,atParam,image_insert,add_comm]

lemma d6_set (t : ZMod p) : points d6 t = {0,1,3,t,t+2,t+3} := by
  simp [points,d6,atParam,image_insert,add_comm]

def seed (p : ℕ) : Finset (ZMod p) := {0,1,3,12,14,15}

def fiveList : Finset (Finset Line) := {a5,b5,c5,d5}
def sixList : Finset (Finset Line) := {a6,b6,c6,d6}

private lemma small_order (hp : 15 ≤ p) (hs : p < 23) : p = 17 ∨ p = 19 := by
  have h := Fact.out (p := p.Prime)
  interval_cases p <;> first | omega | exact absurd h (by decide)

lemma five_lines {L : Finset Line} {t : ZMod p} (hp : 15 ≤ p)
    (hl : L ∈ fiveList) (hb : bad 5 16 (points L t)) : False := by
  simp only [fiveList,mem_insert,mem_singleton] at hl
  by_cases hs : p < 23
  · rcases small_order hp hs with rfl|rfl
    · rcases hl with rfl|rfl|rfl|rfl
      · exact a5_17 _ hb
      · exact b5_17 _ hb
      · exact c5_17 _ hb
      · exact d5_17 _ hb
    · rcases hl with rfl|rfl|rfl|rfl
      · exact a5_19 _ hb
      · exact b5_19 _ hb
      · exact c5_19 _ hb
      · exact d5_19 _ hb
  · apply not_le.mpr hb.2.2
    rcases hl with rfl|rfl|rfl|rfl
    · exact lines_sound check_a5 (by omega) hb.1 hb.2.1
    · exact lines_sound check_b5 (by omega) hb.1 hb.2.1
    · exact lines_sound check_c5 (by omega) hb.1 hb.2.1
    · exact lines_sound check_d5 (by omega) hb.1 hb.2.1

lemma six_lines {L : Finset Line} {t : ZMod p} (hp : 18 ≤ p)
    (hl : L ∈ sixList) (hb : bad 6 19 (points L t)) :
    p = 19 ∧ points L t = seed p := by
  simp only [sixList,mem_insert,mem_singleton] at hl
  by_cases hs : p < 23
  · have h19 : p = 19 := by rcases small_order (by omega : 15 ≤ p) hs with he|he <;> omega
    subst p
    refine ⟨rfl,?_⟩
    rcases hl with rfl|rfl|rfl|rfl
    · exact False.elim (a6_19 _ hb)
    · exact False.elim (b6_19 _ hb)
    · exact False.elim (c6_19 _ hb)
    · rw [d6_19 _ hb,d6_set]
      norm_num [seed]
  · exfalso
    apply not_le.mpr hb.2.2
    rcases hl with rfl|rfl|rfl|rfl
    · exact lines_sound check_a6 (by omega) hb.1 hb.2.1
    · exact lines_sound check_b6 (by omega) hb.1 hb.2.1
    · exact lines_sound check_c6 (by omega) hb.1 hb.2.1
    · exact lines_sound check_d6 (by omega) hb.1 hb.2.1

end Reflection
