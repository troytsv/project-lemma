import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

open Finset

namespace Data2

abbrev W := ℤ × ℤ × ℤ

def pts : Finset W := {(0,0,0), (1,0,0), (0,1,0), (2,1,0), (0,0,1)}

def unpack (n : ℕ) : W := (((n / 49 : ℕ) : ℤ) - 9,
  ((n / 7 % 7 : ℕ) : ℤ) - 3, ((n % 7 : ℕ) : ℤ) - 3)

def sub (a b : W) : W := (a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2)

def pivot (r : W) : ℤ := if r.2.2 = 0 then r.2.1 else r.2.2

def proj (r a : W) : W :=
  if r.2.2 = 0 then
    (r.2.1*a.1-a.2.1*r.1, 0, r.2.1*a.2.2-a.2.1*r.2.2)
  else (r.2.2*a.1-a.2.2*r.1, r.2.2*a.2.1-a.2.2*r.2.1, 0)

-- BEGIN GENERATED DATA
def outList : List W := [360,362,374,416,418,430,458,460,464,465,466,467,472,478,479,514,556,562,563,570,626,668,674,675].map unpack
def badList : List W := [255,257,269,311,313,325,353,355,359,360,361,362,367,369,373,374,381,409,411,415,416,417,418,423,429,430,451,453,457,458,459,460,463,464,466,467,471,472,477,478,479,507,513,514,521,549,555,556,561,562,563,569,570,577,619,625,626,661,667,668,673,674,675].map unpack
private def entries : List (List ℕ) := [
  [0,33,27,7,576,448,0,20,2,1,9,512,7,1024,512,4,0,59,60,1,4544,4,768,1],
  [33,0,28,19,7,896,14,0,768,12,2,1,8,768,896,5,50,768,896,2,832,768,2,768],
  [27,28,0,17,576,7,17,512,47,16,15,512,0,2,1,6,16,896,768,0,704,0,768,640],
  [7,19,17,0,33,27,17,576,14,0,20,576,7,1024,704,0,6,960,0,4,1,704,832,576],
  [768,7,768,33,0,28,896,17,768,23,14,0,19,768,896,14,896,14,896,5,2,832,768,832],
  [704,640,7,27,28,0,704,576,1024,26,25,576,17,14,0,17,17,960,704,6,0,704,832,0],
  [0,14,17,17,640,256,0,33,28,27,29,640,27,1024,27,7,0,2,1,7,7,1,896,512],
  [20,0,640,768,17,768,33,0,768,32,28,27,28,28,896,19,14,768,12,8,896,2,768,896],
  [2,384,47,14,384,896,28,384,0,33,33,33,29,27,896,20,15,0,768,9,704,640,1,640],
  [1,12,16,0,23,26,27,32,33,0,33,33,27,40,27,0,16,50,0,1,57,60,62,1],
  [9,2,15,20,14,25,29,28,33,33,0,33,28,28,40,14,47,14,50,2,56,59,2,62],
  [640,1,640,768,0,768,896,27,33,33,33,0,32,768,28,23,896,768,14,12,896,896,768,2],
  [7,8,0,7,19,17,27,28,29,27,28,32,0,28,27,17,17,47,16,0,4,0,59,60],
  [896,384,2,896,384,14,896,28,27,40,28,384,28,0,33,25,768,17,768,15,704,640,0,640],
  [640,640,1,832,640,0,27,640,1024,27,40,28,27,33,0,26,4736,1024,17,16,0,768,896,0],
  [4,5,6,0,14,17,7,19,20,0,14,23,17,25,26,0,17,14,0,7,7,4,56,57],
  [0,50,16,6,640,17,0,14,15,16,47,640,17,768,4224,17,0,28,27,27,448,7,1024,512],
  [59,384,640,768,14,768,2,384,0,50,14,384,47,17,896,14,28,0,33,29,832,9,7,768],
  [60,640,384,0,640,256,1,12,768,0,50,14,16,768,17,0,27,33,0,27,704,1,1024,7],
  [1,2,0,4,5,6,7,8,9,1,2,12,0,15,16,7,27,29,27,0,7,0,2,1],
  [4416,512,448,1,2,0,7,640,640,57,56,640,4,640,0,7,704,896,832,7,0,17,14,0],
  [4,384,0,448,512,256,1,2,512,60,59,640,0,512,384,4,7,9,1,0,17,0,28,27],
  [384,2,384,512,384,512,640,384,1,62,2,384,59,0,640,56,896,7,896,2,14,28,0,33],
  [1,384,320,384,512,0,448,640,512,1,62,2,60,512,0,57,640,768,7,1,0,27,33,0]
]
-- END GENERATED DATA

def Bounds (r : W) : Prop := r.1.natAbs ≤ 6 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3

def RowProps (r : W) : Prop := Bounds r ∧
  (pivot r = 0 ∨ (∃ b ∈ badList, proj r b = (0,0,0)) ∨
    (21 < (outList.toFinset.image (proj r)).card ∧
      ∃ l : ℤ, (∀ a ∈ outList, l ≤ (proj r a).1 ∧ (proj r a).1 ≤ l+24) ∧
        ((∀ a ∈ outList, (proj r a).1 ≤ l+22) ∨
          (∀ a ∈ outList, (proj r a).1 ≠ l+1 ∧ (proj r a).1 ≠ l+23))))

private def lo (e : ℕ) : ℤ := ((e % 4096 / 64 : ℕ) : ℤ) - 18

private def widthCheck (e : ℕ) (c : ℤ) : Bool :=
  let l := lo e
  if e < 4096 then decide (l ≤ c ∧ c ≤ l+22)
  else decide (l ≤ c ∧ c ≤ l+24 ∧ c ≠ l+1 ∧ c ≠ l+23)

def localCheck (r : W) (e : ℕ) : Bool :=
  decide (r.1.natAbs ≤ 6 ∧ r.2.1.natAbs ≤ 3 ∧ r.2.2.natAbs ≤ 3) &&
  if pivot r = 0 then true else
    let w := e % 64
    if w = 0 then
      let xs := outList.map (proj r)
      decide (21 < xs.dedup.length) && (xs.all fun a => widthCheck e a.1)
    else decide (w-1 < badList.length ∧ proj r badList[w-1]! = (0,0,0))

private def check (i j : ℕ) : Bool :=
  localCheck (sub outList[i]! outList[j]!) (entries[i]!)[j]!

private theorem check_sound {r : W} {e : ℕ} (h : localCheck r e = true) : RowProps r := by
  simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  by_cases hp : pivot r = 0
  · exact Or.inl hp
  by_cases hw : e % 64 = 0
  · have hh := h.2
    simp only [hp, hw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
    have hset : (outList.map (proj r)).toFinset = outList.toFinset.image (proj r) := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, mem_image]
    refine Or.inr (Or.inr ⟨?_, lo e, ?_⟩)
    · have hcard := hh.1
      rwa [← List.card_toFinset, hset] at hcard
    · have hwidth (a : W) (ha : a ∈ outList) := hh.2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      by_cases hlo : e < 4096
      · have narrow (a : W) (ha : a ∈ outList) : lo e ≤ (proj r a).1 ∧ (proj r a).1 ≤ lo e+22 := by
          simpa only [widthCheck, hlo, ↓reduceIte, decide_eq_true_eq] using hwidth a ha
        refine ⟨fun a ha => ⟨(narrow a ha).1, (narrow a ha).2.trans ?_⟩,
          Or.inl (fun a ha => (narrow a ha).2)⟩
        simpa only [add_comm (22 : ℤ) (lo e), add_comm (24 : ℤ) (lo e)] using
          add_le_add_left (by decide : (22 : ℤ) ≤ 24) (lo e)
      · have holes (a : W) (ha : a ∈ outList) : lo e ≤ (proj r a).1 ∧ (proj r a).1 ≤ lo e+24 ∧
            (proj r a).1 ≠ lo e+1 ∧ (proj r a).1 ≠ lo e+23 := by
          simpa only [widthCheck, hlo, ↓reduceIte, decide_eq_true_eq] using hwidth a ha
        exact ⟨fun a ha => ⟨(holes a ha).1, (holes a ha).2.1⟩, Or.inr (fun a ha => (holes a ha).2.2)⟩
  · have hh := h.2
    simp only [hp, hw, ↓reduceIte, decide_eq_true_eq] at hh
    refine Or.inr (Or.inl ⟨_, ?_, hh.2⟩)
    rw [getElem!_pos badList (e % 64 - 1) hh.1]
    exact List.getElem_mem hh.1

private theorem out_length : outList.length = 24 := by decide +kernel

theorem out_card : outList.toFinset.card = 24 := by decide +kernel

private theorem row_props_of_check
    (hall : (List.range 24).all (fun i => (List.range 24).all (check i)) = true)
    {a b : W} (ha : a ∈ outList) (hb : b ∈ outList) : RowProps (sub a b) := by
  obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
  have hi' : i ∈ List.range 24 := List.mem_range.mpr (out_length ▸ hi)
  have hj' : j ∈ List.range 24 := List.mem_range.mpr (out_length ▸ hj)
  have he := List.all_eq_true.mp (List.all_eq_true.mp hall _ hi') _ hj'
  have hi'' : outList[i]! = a := (getElem!_pos outList i hi).trans hai
  have hj'' : outList[j]! = b := (getElem!_pos outList j hj).trans hbj
  apply check_sound
  simpa only [check, hi'', hj''] using he

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pilot : (List.range 24).all (check 0) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 24).all (fun i => (List.range 24).all (check i)) = true := by
  decide +kernel

theorem row_props {a b : W} (ha : a ∈ outList) (hb : b ∈ outList) : RowProps (sub a b) :=
  row_props_of_check checked ha hb

#print axioms Data2.row_props

end Data2
