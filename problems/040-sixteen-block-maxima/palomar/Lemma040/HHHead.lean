module

public import Lemma040.RPDefs
public import Lemma040.HSRows
public import Lemma040.HSChoice

@[expose] public section

/- All choices are made inside the supplied J, with the supplied v. -/
namespace Heavy16.Price
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {A J F : Family} {w v : Weight}

/-- The numeric part only needs the cap on the six chosen masks.
    Each of these three bounds is attained on local eleven-row data. -/
theorem head_budget (j : Eleven A J v) (f : Head J F v) (six : F.card = 6)
    (cap : ∀ S ∈ F, v S ≤ 7) {x : ℝ}
    (attained : ∃ S ∈ F, v S = x) (least : ∀ S ∈ F, x ≤ v S) :
    71 ≤ 30*x ∧ 246 ≤ 5*((∑ S ∈ F, v S) + 5*x) ∧
      492 ≤ 11*((∑ S ∈ F, v S) + 4*x) := by
  obtain ⟨S,hs,eq⟩ := attained
  have outside : (∑ T ∈ J \ F, v T) ≤ ∑ _T ∈ J \ F, x :=
    sum_le_sum fun T ht => (f.order S hs T ht).trans eq.le
  have count : (J \ F).card = 5 := by
    rw [card_sdiff_of_subset f.sub, j.count, six]
  rw [sum_const, nsmul_eq_mul, count, Nat.cast_ofNat] at outside
  have mass := j.mass
  rw [← sum_sdiff f.sub] at mass
  have slope : 246 ≤ 5*((∑ T ∈ F, v T) + 5*x) := by
    linarith only [outside, mass]
  have upper : (∑ T ∈ F.erase S, v T) ≤ ∑ _T ∈ F.erase S, (7 : ℝ) :=
    sum_le_sum fun T ht => cap T (mem_of_mem_erase ht)
  have five : (F.erase S).card = 5 := by rw [card_erase_of_mem hs, six]
  rw [sum_const, nsmul_eq_mul, five, Nat.cast_ofNat] at upper
  have split := add_sum_erase F v hs
  have lower : (∑ _T ∈ F, x) ≤ ∑ T ∈ F, v T := sum_le_sum least
  rw [sum_const, nsmul_eq_mul, six, Nat.cast_ofNat] at lower
  exact ⟨by linarith only [slope, upper, split, eq], slope, by linarith only [lower, slope]⟩

/-- The local hypotheses can hold even without a full scaled family. -/
theorem local_six (j : Eleven A J v) (f : Head J F v) (six : F.card = 6)
    (sub : ∀ S ∈ F, S ⊆ range 16)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty)
    (cap : ∀ S ∈ F, v S ≤ 7)
    (matrix : ∀ S ∈ F, (∑ T ∈ F, contact S T * v T) ≤ 21) :
    ∃ x, Six F v x 11 := by
  obtain ⟨S,hs,least⟩ := exists_min_image F v f.nonempty
  have att : ∃ T ∈ F, v T = v S := ⟨S,hs,rfl⟩
  obtain ⟨pos,slope,flat⟩ := head_budget j f six cap att least
  have four : ∀ T ∈ F, T.card = 4 := fun T ht => j.four T (f.sub ht)
  refine ⟨v S,six,sub,meet,four,by linarith only [pos],att,
    fun T ht => ⟨least T ht,cap T ht⟩,?_,matrix,by decide,?_,?_⟩
  · intro T ht
    rw [contact, inter_self, four T ht, Nat.cast_ofNat]
    linarith
  · rw [show 11-6 = (5 : Nat) from rfl, Nat.cast_ofNat, Nat.cast_ofNat]
    apply max_le <;> linarith only [slope]
  · linarith only [flat]

/-- Works for every size-six head of J. In particular the cut is positive,
    even when some of the five unused rows have weight zero. -/
theorem at_head (h : Scaled A w v) (j : Eleven A J v) (f : Head J F v)
    (six : F.card = 6) : ∃ x, Six F v x 11 := by
  have sub : F ⊆ A := f.sub.trans j.sub
  have four : ∀ S ∈ F, S.card = 4 := fun S hs => j.four S (f.sub hs)
  refine local_six j f six (fun S hs => h.sub S (sub hs))
    (fun S hs T ht => h.meet S (sub hs) T (sub ht))
    (fun S hs => cap4 h (sub hs) (four S hs)) ?_
  intro S hs
  have r := row h (sub hs) sub
  rw [four S hs, Nat.cast_ofNat] at r
  linarith only [r]

theorem choose_head (j : Eleven A J v) : ∃ F, Head J F v ∧ F.card = 6 := by
  obtain ⟨F,x,sub,six,⟨S,hs,_⟩,inside,outside⟩ :=
    choose_six J v (by rw [j.count]; decide)
  refine ⟨F,⟨sub,⟨S,hs⟩,?_⟩,six⟩
  intro T ht U hu
  obtain ⟨a,b⟩ := mem_sdiff.mp hu
  exact (outside U a b).trans (inside T ht)

theorem select_head (h : Scaled A w v) (j : Eleven A J v) :
    ∃ F x, Head J F v ∧ Six F v x 11 := by
  obtain ⟨F,f,six⟩ := choose_head j
  obtain ⟨x,hx⟩ := at_head h j f six
  exact ⟨F,x,f,hx⟩

end Heavy16.Price
