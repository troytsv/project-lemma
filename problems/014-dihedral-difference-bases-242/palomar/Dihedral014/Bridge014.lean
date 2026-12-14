module

public import Dihedral014.Search014

@[expose] public section

namespace Normalized014

def good (_h k : Nat) : Axis → Prop
  | .tail i => (digitStripe i (digit k i)).testBit k = true
  | _ => True

private theorem sum_digit {u v z : Nat} (hu : u < 11) (hv : v < 11)
    (hz : (u+11-v)%11 = z) : (z+v)%11 = u := by omega

private theorem sub_digit {u v z : Nat} (hu : u < 11) (hv : v < 11)
    (hz : (u+11-v)%11 = z) : (u+11-z)%11 = v := by omega

theorem pair_bit {h k z : Nat} {a b : Axis} (hf : full.testBit k = true)
    (ha : value h k a < 11) (hb : value h k b < 11) (ga : good h k a) (gb : good h k b)
    (hz : (value h k a + 11 - value h k b)%11 = z) :
    (pairMask h z a b).testBit k = true := by
  have hl := sum_digit ha hb hz
  have hr := sub_digit ha hb hz
  cases a <;> cases b <;> simp only [pairMask, value, good, memo_eq] at *
  all_goals first | simpa [hz] using hf | rwa [hl] | rwa [hr] | skip
  rename_i i j
  apply unite_bit (x := digitStripe i ((z+digit k j)%11) &&& digitStripe j (digit k j))
  · exact List.mem_map_of_mem (List.mem_range.mpr hb)
  · simp [hl,ga,gb]

private theorem first_eq (h k : Nat) {a : Axis} (ha : isTail a = false) :
    value h k a = value h 0 a := by cases a <;> simp_all [isTail,value]

private theorem tail_same {a b : Axis} {h z : Nat}
    (ha : isTail a = true) (hb : isTail b = true) :
    pairMask 0 z a b = pairMask h z a b := by
  cases a <;> cases b <;> simp_all [isTail,pairMask]

theorem row_bit {h k t : Nat} {a b : Nat × Axis}
    (hf : full.testBit k = true)
    (ha : a ∈ atoms) (hb : b ∈ atoms) (hla : a.1 < 11) (hlb : b.1 < 11)
    (hva : value h k a.2 < 11) (hvb : value h k b.2 < 11)
    (ga : good h k a.2) (gb : good h k b.2)
    (hit0 : (point h k a + 121 - point h k b) % 121 = t) :
    (row h t).testBit k = true := by
  unfold point at hit0
  have hl : (a.1 + 11 - b.1)%11 = t%11 := by omega
  have hd : (value h k a.2 + 11 - value h k b.2)%11 = offset t (a,b) := by
    change _ = (t/11 + (if a.1 < b.1 then 1 else 0)) % 11
    split <;> omega
  have hp : (a,b) ∈ pairs (t%11) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩,by simpa using hl⟩
  have hx := pair_bit hf hva hvb ga gb hd
  unfold row
  split
  · exact hf
  rename_i hn
  cases haT : isTail a.2 <;> cases hbT : isTail b.2
  · have hh : hit h t (a,b) = true := by
      simpa [hit, ← first_eq h k haT, ← first_eq h k hbT] using hd
    have inside : (a,b) ∈ fixedPairs (t%11) := List.mem_filter.mpr ⟨hp,by simp [haT,hbT]⟩
    exact False.elim (hn (List.any_eq_true.mpr ⟨(a,b),inside,hh⟩))
  · have inside : (a,b) ∈ mixedPairs (t%11) := List.mem_filter.mpr ⟨hp,by simp [haT,hbT]⟩
    have bit := unite_bit (List.mem_map_of_mem (f := fun ab : Pair =>
      pairMask h (offset t ab) ab.1.2 ab.2.2) inside) hx
    simp [mixedMask,bit]
  · have inside : (a,b) ∈ mixedPairs (t%11) := List.mem_filter.mpr ⟨hp,by simp [haT,hbT]⟩
    have bit := unite_bit (List.mem_map_of_mem (f := fun ab : Pair =>
      pairMask h (offset t ab) ab.1.2 ab.2.2) inside) hx
    simp [mixedMask,bit]
  · have inside : (a,b) ∈ tailPairs (t%11) := List.mem_filter.mpr ⟨hp,by simp [haT,hbT]⟩
    have hh := tail_same (z := offset t (a,b)) (h := h) haT hbT
    have bit := unite_bit (List.mem_map_of_mem (f := fun ab : Pair =>
      pairMask 0 (offset t ab) ab.1.2 ab.2.2) inside) (hh ▸ hx)
    simp [bothMask,bit]

def headOf (d : Fin 9 → Fin 11) := byte5 (d 0) (d 1) (d 2) (d 3) 0
def tailOf (d : Fin 9 → Fin 11) := byte5 (d 4) (d 5) (d 6) (d 7) (d 8)

private theorem digits (a b c d e : Fin 11) :
    let k := byte5 a b c d e
    digit k 0 = a ∧ digit k 1 = b ∧ digit k 2 = c ∧ digit k 3 = d ∧ digit k 4 = e := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have he := e.isLt
  simp only [byte5, digit, Nat.reducePow, Nat.div_one]
  omega

theorem head_bound (d : Fin 9 → Fin 11) : headOf d < 14641 := by
  have a := (d 0).isLt
  have b := (d 1).isLt
  have c := (d 2).isLt
  have e := (d 3).isLt
  simp only [headOf, byte5]
  omega

private theorem full_bit (d : Fin 9 → Fin 11) : full.testBit (tailOf d) = true := by
  apply ones_bit
  have a := (d 4).isLt
  have b := (d 5).isLt
  have c := (d 6).isLt
  have e := (d 7).isLt
  have f := (d 8).isLt
  simp only [tailOf,byte5]
  omega

private theorem encoded (d : Fin 9 → Fin 11) :
    atoms.map (point (headOf d) (tailOf d)) = reps d := by
  obtain ⟨h0,h1,h2,h3,_⟩ := digits (d 0) (d 1) (d 2) (d 3) 0
  have z : ((0 : Fin 11) : Nat) = 0 := rfl
  rw [z] at h0 h1 h2 h3
  obtain ⟨k0,k1,k2,k3,k4⟩ := digits (d 4) (d 5) (d 6) (d 7) (d 8)
  change _ = [0,11,1,2+11*(d 0).val,3+11*(d 1).val,4+11*(d 2).val,
    5+11*(d 3).val,6+11*(d 4).val,7+11*(d 5).val,8+11*(d 6).val,
    9+11*(d 7).val,10+11*(d 8).val]
  simp [atoms,point,value,headOf,tailOf,h0,h1,h2,h3,k0,k1,k2,k3,k4]

private theorem atom_info (d : Fin 9 → Fin 11) (a : Nat × Axis) (ha : a ∈ atoms) :
    a.1 < 11 ∧ value (headOf d) (tailOf d) a.2 < 11 ∧ good (headOf d) (tailOf d) a.2 := by
  obtain ⟨k0,k1,k2,k3,k4⟩ := digits (d 4) (d 5) (d 6) (d 7) (d 8)
  obtain ⟨s0,s1,s2,s3,s4⟩ := stripe_encoding (d 4) (d 5) (d 6) (d 7) (d 8)
  have dlt (x i : Nat) : digit x i < 11 := Nat.mod_lt _ (by decide)
  simp only [atoms,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [value,good,tailOf,k0,k1,k2,k3,k4,s0,s1,s2,s3,s4,dlt]

private theorem target_bounds {t : Nat} (ht : t ∈ targets) : t < 121 ∧ t % 11 ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  have h := List.mem_range.mp hu
  omega

theorem missing_from_audit (all : ∀ h < 14641, check h = true) (d : Fin 9 → Fin 11) : Missing d := by
  classical
  apply Classical.byContradiction
  intro neg
  have hrows : ∀ t ∈ targets, (row (headOf d) t).testBit (tailOf d) = true := by
    intro t ht
    have ex : ∃ a ∈ reps d, ∃ b ∈ reps d, (a+121-b)%121=t := by
      apply Classical.byContradiction
      intro none
      apply neg
      exact ⟨⟨t,(target_bounds ht).1⟩,(target_bounds ht).2,
        fun a ha b hb e => none ⟨a,ha,b,hb,e⟩⟩
    obtain ⟨a,ha,b,hb,e⟩ := ex
    rw [← encoded d] at ha hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨lx,vx,gx⟩ := atom_info d x hx
    obtain ⟨ly,vy,gy⟩ := atom_info d y hy
    exact row_bit (full_bit d) hx hy lx ly vx vy gx gy e
  have hf := kill_sound targets full (full_bit d) hrows
  have ht := all (headOf d) (head_bound d)
  unfold check at ht
  simp [hf] at ht

end Normalized014
