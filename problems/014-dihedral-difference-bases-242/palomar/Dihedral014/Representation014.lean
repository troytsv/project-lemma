module

public import Dihedral014.Affine014
public import Dihedral014.NormalizedModel

@[expose] public section

namespace Dihedral014

private def tag (x : Z) : Fin 12 :=
  if x = 11 then 11 else ⟨(red x).val, Nat.lt_trans (ZMod.val_lt _) (by decide)⟩

private theorem red_val (x : Z) : (red x).val = x.val % 11 := by
  revert x
  decide +kernel

private theorem modsub (x y : Z) : (x.val + 121 - y.val) % 121 = (x - y).val := by
  have hy : y.val ≤ x.val + 121 := by have := ZMod.val_lt y; omega
  rw [← ZMod.val_natCast, Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem represented {C : Finset Z} (hc : C.card = 12) (hclasses : FullClasses C)
    (h0 : (0 : Z) ∈ C) (h11 : (11 : Z) ∈ C) (h1 : (1 : Z) ∈ C) :
    ∃ d : Fin 9 → Fin 11, ∀ x ∈ C, x.val ∈ Normalized014.reps d := by
  classical
  have inject : Function.Injective (fun x : C => tag x.val) := by
    refine ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_,by simp [hc]⟩).1
    intro i
    by_cases last : i.val = 11
    · exact ⟨⟨11,h11⟩,Fin.ext (by simpa [tag] using last.symm)⟩
    by_cases zero : i.val = 0
    · exact ⟨⟨0,h0⟩,Fin.ext ((by decide : (tag 0).val = 0).trans zero.symm)⟩
    have bound : i.val < 11 := by omega
    obtain ⟨b,hb,hr⟩ := hclasses (i.val : F)
    have hv : (red b).val = i.val := by rw [hr, ZMod.val_natCast_of_lt bound]
    have kne : b ≠ 11 := by
      rintro rfl
      exact zero (hv.symm.trans (by decide))
    exact ⟨⟨b,hb⟩,Fin.ext (by simpa [tag,kne] using hv)⟩
  choose x hx hr using (fun i : Fin 9 => hclasses ((i.val+2 : ℕ) : F))
  have hrv (i : Fin 9) : (red (x i)).val = i.val + 2 := by
    rw [hr,ZMod.val_natCast_of_lt (by omega)]
  let d (i : Fin 9) : Fin 11 := ⟨(x i).val / 11, by have := ZMod.val_lt (x i); omega⟩
  refine ⟨d,?_⟩
  intro b hb
  by_cases first : b = 11
  · subst b; change 11 ∈ _; simp [Normalized014.reps]
  have tb : (tag b).val = (red b).val := by simp [tag,first]
  have eq_of_tag (a : Z) (ha : a ∈ C) (h : (tag a).val = (red b).val) : b = a := by
    exact congrArg Subtype.val (@inject ⟨b,hb⟩ ⟨a,ha⟩ (Fin.ext (tb.trans h.symm)))
  by_cases zero : (red b).val = 0
  · have eq := eq_of_tag 0 h0 (zero ▸ (by decide))
    subst b; change 0 ∈ _; simp [Normalized014.reps]
  by_cases one : (red b).val = 1
  · have eq := eq_of_tag 1 h1 (one ▸ (by decide))
    subst b; change 1 ∈ _; simp [Normalized014.reps]
  let i : Fin 9 := ⟨(red b).val-2,by have := ZMod.val_lt (red b); omega⟩
  have val : i.val+2 = (red b).val := by dsimp [i]; omega
  have different : x i ≠ 11 := by
    intro h
    have hz : (red (x i)).val = 0 := h ▸ (by decide)
    have := hrv i
    omega
  have eq := eq_of_tag (x i) (hx i) (by simpa [tag, different] using (hrv i).trans val)
  have mem : i.val+2+11*(d i).val ∈ Normalized014.reps d := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
  have hrem := red_val (x i)
  rw [hrv] at hrem
  have : i.val+2+11*(d i).val = (x i).val := by dsimp [d]; omega
  simpa only [eq,this] using mem

theorem normalized_refutes (rejected : ∀ d, Normalized014.Missing d)
    {B : Finset Z} (size : B.card = 12) (classes : FullClasses B) (covers : OffCovered B) :
    False := by
  obtain ⟨C,hc,hclasses,hcovers,h0,h11,h1⟩ := anchor size classes covers
  obtain ⟨d,hd⟩ := represented hc hclasses h0 h11 h1
  obtain ⟨t,ht,hm⟩ := rejected d
  let q : Z := (t.val : ℕ)
  have qval : q.val = t.val := ZMod.val_natCast_of_lt t.isLt
  have hq : red q ≠ 0 := by
    intro h
    apply ht
    rw [← qval, ← red_val, h]
    rfl
  obtain ⟨a,ha,b,hb,hab⟩ := hcovers q hq
  exact hm _ (hd _ ha) _ (hd _ hb) (by rw [modsub,hab,qval])

end Dihedral014
