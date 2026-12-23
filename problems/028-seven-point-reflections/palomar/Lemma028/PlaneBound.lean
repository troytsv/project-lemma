module

public import Lemma028.Planar
public import Lemma028.SevenLeaf

@[expose] public section

namespace ZoneSeven
open Seven Finset Reflection019

def value (t a b : ℤ) (p : ℕ × ℕ) := t+a*(p.1:ℤ)+b*(p.2:ℤ)
def support (B : Plane) (t a b : ℤ) := B.toFinset.image (value t a b)

theorem distinct_correct {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (l : List α) :
    distinctCount l = l.toFinset.card := by
  induction l with
  | nil => simp [distinctCount]
  | cons x xs ih =>
    rw [distinctCount,List.toFinset_cons,ih]
    by_cases h : x ∈ xs
    · rw [ite_eq_left (by simpa using h),insert_eq_of_mem (List.mem_toFinset.mpr h)]
    · rw [ite_eq_right (by simpa using h),card_insert_of_notMem (by simpa using h)]

theorem axes {B : Plane} {a b t : ℤ} (bad : Bad (support B t a b)) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  have le : (support B t 0 0).card ≤ ({t} : Finset ℤ).card := by
    apply card_le_card
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [value]
  rw [bad.n,card_singleton] at le
  omega

/-- A low-score specialization collapses two different vector outputs. Taking
the perpendicular to their difference gives a bounded direction. -/
theorem ray {B : Plane} {w h : ℕ} {a b t : ℤ}
    (box : ∀ i ∈ B, i.1 ≤ w ∧ i.2 ≤ h)
    (many : 36 < distinctCount (cutOutputs B)) (bad : Bad (support B t a b)) :
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r.natAbs ≤ 3*h ∧ s.natAbs ≤ 3*w ∧ r*b=s*a := by
  let F := fun v : ℤ × ℤ => t+a*v.1+b*v.2
  let U := (cutOutputs B).toFinset
  let R := reflections (support B t a b)
  have hh : R.card < U.card := bad.hi.trans_lt (by rwa [distinct_correct] at many)
  have mv (x : ℕ × ℕ) (hx : x ∈ B) : value t a b x ∈ support B t a b :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hx)
  have info (z : ℤ × ℤ) (hz : z ∈ U) :
      F z ∈ R ∧ -(w:ℤ) ≤ z.1 ∧ z.1 ≤ 2*w ∧ -(h:ℤ) ≤ z.2 ∧ z.2 ≤ 2*h := by
    obtain ⟨x,hx,hys⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hys
    refine ⟨mem_reflections.mpr ⟨_,mv x hx,_,mv y hy,?_⟩,?_⟩
    · simp only [F,value]; ring
    · obtain ⟨_,_⟩ := box _ hx
      obtain ⟨_,_⟩ := box _ hy
      dsimp
      omega
  have maps : Set.MapsTo F U R := fun z hz => (info _ hz).1
  obtain ⟨x,hx,y,hy,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh maps
  have ex := (info _ hx).2
  have ey := (info _ hy).2
  refine ⟨x.2-y.2,y.1-x.1,?_,by omega,by omega,?_⟩
  · by_contra! eq
    exact ne (Prod.ext (by omega) (by omega))
  · dsimp [F] at he
    linear_combination he

/-- The two signs suffice. A common factor of a direction does not affect
the direction. A zero coordinate occurs only in the first case. -/
theorem signed {a b r s : ℤ} (ne : r ≠ 0 ∨ s ≠ 0) (par : r*b = s*a) :
    ∃ i j : ℕ, i ≤ r.natAbs ∧ j ≤ s.natAbs ∧ Nat.gcd i j = 1 ∧
      ((i:ℤ)*b = (j:ℤ)*a ∨ (i ≠ 0 ∧ j ≠ 0 ∧ (i:ℤ)*b = -(j:ℤ)*a)) := by
  have pos : 0 < Nat.gcd r.natAbs s.natAbs := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := Nat.gcd_eq_zero_iff.mp he
    omega
  obtain ⟨g,i,j,hg,co,hi,hj⟩ := Nat.exists_coprime' pos
  refine ⟨i,j,hi.symm ▸ Nat.le_mul_of_pos_right i hg,
    hj.symm ▸ Nat.le_mul_of_pos_right j hg,co.gcd_eq_one,?_⟩
  have hrg : (r.natAbs:ℤ) = (i:ℤ)*g := by exact_mod_cast hi
  have hsg : (s.natAbs:ℤ) = (j:ℤ)*g := by exact_mod_cast hj
  have ha : (r.natAbs:ℤ)*b = (s.natAbs:ℤ)*a ∨ (r.natAbs:ℤ)*b = -(s.natAbs:ℤ)*a := by
    by_cases hr : r < 0 <;> by_cases hs : s < 0
    · left
      rw [show (r.natAbs:ℤ) = -r by omega, show (s.natAbs:ℤ) = -s by omega]
      linear_combination -par
    · right
      rw [show (r.natAbs:ℤ) = -r by omega, show (s.natAbs:ℤ) = s by omega]
      linear_combination -par
    · right
      rw [show (r.natAbs:ℤ) = r by omega, show (s.natAbs:ℤ) = -s by omega]
      linear_combination par
    · left
      rw [show (r.natAbs:ℤ) = r by omega, show (s.natAbs:ℤ) = s by omega]
      exact par
  rw [hrg,hsg] at ha
  have ng : (g:ℤ) ≠ 0 := by omega
  rcases ha with h|h
  · left
    apply mul_left_cancel₀ ng
    linear_combination h
  · have e : (i:ℤ)*b = -(j:ℤ)*a := by
      apply mul_left_cancel₀ ng
      linear_combination h
    by_cases h0 : i=0 ∨ j=0
    · left
      rw [neg_mul] at e
      rcases h0 with hi0|hj0
      · rw [hi0,Nat.cast_zero,zero_mul] at e ⊢
        omega
      · rw [hj0,Nat.cast_zero,zero_mul] at e ⊢
        omega
    · exact Or.inr ⟨by tauto,by tauto,e⟩

end ZoneSeven
