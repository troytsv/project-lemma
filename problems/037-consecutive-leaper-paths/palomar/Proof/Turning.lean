module

public import Proof.Path

@[expose] public section

namespace Thin
open Zebra Finset

variable {m : ℕ}

/-- A cyclic successor works without a NeZero instance, including the
    vacuous case in which there is no index. -/
def turn (i : Fin m) : Fin m := ⟨if i.val+1 < m then i.val+1 else 0,by split <;> omega⟩

theorem turn_val (i : Fin m) (h : i.val+1<m) : (turn i).val=i.val+1 := ite_eq_left h

theorem turn_last (i : Fin m) (h : i.val+1=m) : (turn i).val=0 :=
  ite_eq_right (show ¬ i.val+1<m by omega)

theorem turn_inj : Function.Injective (@turn m) := by
  intro x y h
  have e := congrArg Fin.val h
  simp only [turn] at e
  apply Fin.ext
  split_ifs at e <;> omega

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} {f : Fin m → V}

def touched (T : Finset V) (f : Fin m → V) : Finset (Fin m) :=
  univ.filter (fun i => f i ∈ T)
def ahead (T : Finset V) (f : Fin m → V) : Finset (Fin m) :=
  univ.filter (fun i => f (turn i) ∈ T)
def pairs (T : Finset V) (f : Fin m → V) := touched T f ∩ ahead T f

variable {T : Finset V} {i : Fin m}

theorem seen : i ∈ touched T f ↔ f i ∈ T := by simp [touched]

theorem seen_next : i ∈ ahead T f ↔ f (turn i) ∈ T := by simp [ahead]

theorem in_pairs : i ∈ pairs T f ↔ f i ∈ T ∧ f (turn i) ∈ T := by
  rw [pairs,mem_inter,seen,seen_next]

theorem cover_visit (T : Finset V) (f : Fin m → V) : (touched T f).image f ⊆ T := by
  intro x h
  obtain ⟨j,u,rfl⟩ := mem_image.mp h
  exact seen.mp u

theorem advance_size (T : Finset V) (f : Fin m → V) :
    (ahead T f).card = (touched T f).card := by
  have h : (ahead T f).image turn = touched T f := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact seen.mpr (seen_next.mp hj)
    intro hi
    obtain ⟨j,rfl⟩ := ((Fintype.bijective_iff_injective_and_card (@turn m)).mpr
      ⟨turn_inj,rfl⟩).2 i
    exact mem_image.mpr ⟨j,seen_next.mpr (seen.mp hi),rfl⟩
  exact (card_image_of_injective _ turn_inj).symm.trans (congrArg Finset.card h)

def MixedSet (T : Finset V) (color : V → ℕ) :=
  ∃ x ∈ T, ∃ y ∈ T, color x ≠ color y

/-- With no consecutive cover vertices, the color of the cover vertices
    is constant. This applies to the linear part even for cycles. -/
theorem need_pair (p : IsPath adj f) (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (color : V → ℕ) (flip : ∀ x y, adj x y → color x + color y = 1)
    (mix : MixedSet ((touched T f).image f) color) :
    ∃ i ∈ pairs T f, i.val+1 < m := by
  obtain ⟨x,hx,y,hy,diff⟩ := mix
  obtain ⟨i,a,rfl⟩ := mem_image.mp hx
  obtain ⟨j,b,rfl⟩ := mem_image.mp hy
  by_contra no
  let label (k : Fin m) := if f k ∈ T then color (f k) else 1-color (f k)
  have step (u v : Fin m) (e : u.val+1=v.val) : label u=label v := by
    have legal := p.2 u v e.symm
    have s := flip _ _ legal
    have t := hit _ _ legal
    have one : ¬ (f u ∈ T ∧ f v ∈ T) := by
      have g : u.val+1<m := by omega
      have eq : turn u=v := Fin.ext ((turn_val _ g).trans e)
      exact fun h => no ⟨u,in_pairs.mpr (by rw [eq]; exact h),g⟩
    unfold label
    split_ifs <;> first | omega | tauto
  let z : Fin m := ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have equal (k : ℕ) (h : k<m) : label ⟨k,h⟩=label z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have l : k<m := by omega
      exact (step ⟨k,l⟩ _ rfl).symm.trans (ih l)
  have h : label i=label j := (equal _ i.isLt).trans (equal _ j.isLt).symm
  exact diff (by simpa only [label,ite_eq_left (seen.mp a),ite_eq_left (seen.mp b)] using h)

/-- A path meeting twice the cover size needs exactly one direct cover
    jump and two exterior endpoints. A cycle two short of this bound needs
    exactly two such jumps if both colors survive a single omission.
    In both cases the whole cover occurs. -/
theorem equal_cover {c : Bool} (hm : 0<m)
    (p : IsPath adj f) (back : c=true → Closes adj f)
    (hit : ∀ x y, adj x y → x ∈ T ∨ y ∈ T)
    (color : V → ℕ) (flip : ∀ x y, adj x y → color x + color y = 1)
    (rich : ∀ S ⊆ T, T.card ≤ S.card + (if c then 1 else 0) → MixedSet S color)
    (exactly : m + (if c then 2 else 0) = 2*T.card) :
    (∀ x ∈ T, ∃ i, f i = x) ∧ (pairs T f).card = (if c then 2 else 1) ∧
    (c=false → ∀ i : Fin m, i.val+1=m → f i ∉ T ∧ f (turn i) ∉ T) := by
  let S := (touched T f).image f
  let U := touched T f ∪ ahead T f
  have counted : S.card = (touched T f).card := card_image_of_injective _ p.1
  have upper : S.card ≤ T.card := card_le_card (cover_visit T f)
  have identity : U.card + (pairs T f).card = 2*S.card := by
    rw [counted,Nat.two_mul]
    exact (card_union_add_card_inter _ _).trans (by rw [advance_size])
  let z : Fin m := ⟨m-1,by omega⟩
  have available (i : Fin m) (l : i.val+1<m ∨ c=true) : i ∈ U := by
    have e : adj (f i) (f (turn i)) := by
      by_cases t : i.val+1<m
      · exact p.2 _ _ (turn_val _ t)
      have a : i.val+1=m := by omega
      exact (back (l.resolve_left t)).2 i _ a (turn_last _ a)
    exact mem_union.mpr ((hit _ _ e).imp seen.mpr seen_next.mpr)
  have lower : m ≤ U.card + (if c then 0 else 1) := by
    cases c
    · have all : univ.erase z ⊆ U := by
        intro i a
        have n : i.val≠m-1 := fun e => (mem_erase.mp a).1 (Fin.ext e)
        exact available i (.inl (by omega))
      have b := card_le_card all
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
      exact show m≤U.card+1 by omega
    have a : univ ⊆ U := fun i _ => available i (.inr rfl)
    simpa using card_le_card a
  have t := rich S (cover_visit _ _) (by
    cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at lower exactly ⊢ <;> omega)
  obtain ⟨i,hi,_⟩ := need_pair p hit color flip t
  have nonempty := card_pos.mpr (show (pairs T f).Nonempty from ⟨i,hi⟩)
  have up : U.card ≤ m := by simpa using card_le_univ U
  have eq : S=T := eq_of_subset_of_card_le (cover_visit _ _) (by
    cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at lower exactly <;> omega)
  refine ⟨?_,?_,?_⟩
  · intro x h
    obtain ⟨j,_,hj⟩ := mem_image.mp (show x ∈ S from eq.symm ▸ h)
    exact ⟨j,hj⟩
  · rw [eq] at identity
    cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at lower exactly ⊢ <;> omega
  intro a j l
  subst c
  have miss : j ∉ U := by
    intro h
    have all : univ ⊆ U := by
      intro i _
      by_cases d : i=j
      · exact d ▸ h
      have ne : i.val≠j.val := fun e => d (Fin.ext e)
      exact available i (.inl (by omega))
    have bound : m≤U.card := by simpa using card_le_card all
    simp only [Bool.false_eq_true,↓reduceIte] at exactly
    omega
  exact ⟨fun h => miss (mem_union.mpr (.inl (seen.mpr h))),
    fun h => miss (mem_union.mpr (.inr (seen_next.mpr h)))⟩

end Thin
