module

public import Proof.Blades

@[expose] public section
namespace Thin.Square
open Zebra Finset

variable {m r : ℕ} {f : Fin m → Sq r} {c : Bool}

def quota (c : Bool) (k : ℕ) := if c then 0 else k

open scoped Classical in
noncomputable def spans (c : Bool) (m : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => interior c i ∧ interior c (turn i))

theorem in_spans {i : Fin m} : i ∈ spans c m ↔ interior c i ∧ interior c (turn i) := by
  classical
  simp [spans]

theorem size_used (f : Fin m → Sq r) (c : Bool) (hm : 5≤m) :
    (used c f (fun _ => True)).card + quota c 2 = m := by
  classical
  cases c
  · let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨m-1,by omega⟩
    have e : used false f (fun _ => True) = (univ.erase a).erase b := by
      ext i; simp only [used_at,interior,mem_erase,mem_univ,Fin.ext_iff,a,b,
        Bool.false_eq_true,false_or,and_true,Ne];omega
    have u : b∈(univ.erase a) := mem_erase.mpr
      ⟨by intro z;have := congrArg Fin.val z;dsimp only [a,b] at this;omega,mem_univ _⟩
    rw [e,card_erase_of_mem u,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    change _+2=m;omega
  have e : used true f (fun _ => True)=univ := by ext;simp [interior]
  rw [e,card_univ,Fintype.card_fin];rfl

theorem size_spans (f : Fin m → Sq r) (c : Bool) (hm : 5≤m) :
    (spans c m).card + quota c 3 = m := by
  have total := size_used f c hm
  cases c
  · let q : Fin m := ⟨m-2,by omega⟩
    have inside : q ∈ used false f (fun _ => True) :=
      used_at.mpr ⟨.inr (by simp only [q];omega),trivial⟩
    have e : spans false m = (used false f (fun _ => True)).erase q := by
      ext i
      have := orderNext i
      simp only [in_spans,used_at,mem_erase,interior,Bool.false_eq_true,false_or,
        and_true,Ne,Fin.ext_iff,q];omega
    rw [e,card_erase_of_mem inside]
    simp only [quota,Bool.false_eq_true,↓reduceIte] at total ⊢;omega
  have e : spans true m=univ := by ext;simp [in_spans,interior]
  rw [e,card_univ,Fintype.card_fin];rfl

def black {r : ℕ} (p : Sq r) := shade p=1

theorem prev_turn (i : Fin m) : prev (turn i)=i := by
  have l := orderPrev (turn i)
  have h := orderNext i
  exact Fin.ext (by omega)

/-- Count the steps remaining after deleting both ends of an open path.
    Every one is incident to an odd square. At equality the discarded
    endpoints must themselves be odd. -/
theorem steps_count (hm : 5≤m) (t : IsPath (Leap r) f) (z : c=true → Closes (Leap r) f) :
    m ≤ 2*(used c f black).card+quota c 3 ∧
    (m=2*(used c f black).card+quota c 3 → c=false →
        ∀ i : Fin m, i.val=0 ∨ i.val+1=m → black (f i)) := by
  let T := used c f black
  have n := size_spans f c hm
  have incl : spans c m ⊆ T ∪ T.image prev := by
    intro i e
    obtain ⟨a,h⟩ := in_spans.mp e
    have b := shade_flip _ _ (neighbors t z a).2
    by_cases o : shade (f i)=1
    · exact mem_union.mpr (.inl (used_at.mpr ⟨a,o⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨turn i,used_at.mpr
      ⟨h,show shade (f (turn i))=1 by omega⟩,prev_turn _⟩))
  have small := card_le_card incl
  have cap := card_union_le T (T.image prev)
  rw [card_image_of_injective _ prev_inj] at cap
  change m≤2*T.card+_ ∧ (m=2*T.card+_ → _)
  refine ⟨by omega,?_⟩
  intro tight ec i endAt
  have all := eq_of_subset_of_card_le incl (by omega)
  subst c
  rcases endAt with s|s
  · have j : (turn i).val=i.val+1 := ((orderNext i).resolve_right (by omega)).symm
    have a := t.2 i (turn i) j
    have bit := shade_flip _ _ a
    by_contra d
    unfold black at d
    have e : turn i ∈ T := used_at.mpr ⟨.inr (by omega),show shade (f (turn i))=1 by omega⟩
    have v : i ∈ spans false m := by
      rw [all]; exact mem_union.mpr (.inr (mem_image.mpr ⟨_,e,prev_turn i⟩))
    have h := (in_spans.mp v).1
    simp [interior,s] at h
  have j : (prev i).val+1=i.val := (orderPrev i).resolve_right (by omega)
  have a := t.2 (prev i) i j.symm
  have bit := shade_flip _ _ a
  by_contra d
  unfold black at d
  have e : prev i ∈ T := used_at.mpr ⟨.inr (by omega),show shade (f (prev i))=1 by omega⟩
  have v : prev i ∈ spans false m := by
    rw [all]; exact mem_union.mpr (.inl e)
  have h := (in_spans.mp v).2
  have g := orderNext (prev i)
  simp only [interior,Bool.false_eq_true,false_or] at h
  omega

end Thin.Square
