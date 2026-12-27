import RecRecover
import StableFibreFault

/-! The explicit height construction, with the very same cross at each
of the first r powers of three. The original deletion proof supplies the
disjoint-level lemmas. We compute the actual rows kept and the exact cost
in unique sums, including the two neighboring thresholds. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple AbelianFour.Literal FibreStep

def Q : Finset Level.Board := Level.layer 0 rows
def arms : Finset Point := {(1,0),(2,0),(0,1),(0,2)}
def tower : ℕ → Finset Level.Board
  | 0 => ∅
  | r+1 => tower r ∪ Level.layer (3^r) arms
def board (r : ℕ) : Finset Level.Board := tower r ∪ Level.layer (3^r) rows

private lemma arm_data :
    Free arms ∧ arms.card = 4 ∧ (sums arms rows).card = 8 := by
  refine ⟨?_,?_,?_⟩
  · unfold Free
    decide +kernel
  all_goals decide +kernel

private lemma tower_data (r : ℕ) :
    Level.Below (tower r) (3^r) ∧ Free (tower r) ∧ (tower r).card = 4*r ∧
    (sums (tower r) Q).card = 2*(tower r).card := by
  unfold Q
  induction r with
  | zero => simp [tower,Level.Below,Free,sums]
  | succ r ih =>
    obtain ⟨h,free,n,e⟩ := ih
    rw [tower,pow_succ,mul_comm (3^r : ℤ)]
    refine ⟨h.grow arms,h.free_union free arm_data.1,?_,?_⟩
    · rw [card_union_of_disjoint (h.apart arms),Level.layer_card,arm_data.2.1,n]
      omega
    · rw [union_sums,card_union_of_disjoint (h.outputs arms),e,Level.layer_sums,arm_data.2.2,
        card_union_of_disjoint (h.apart arms),Level.layer_card,arm_data.2.1]
      omega

theorem exact_family (r : ℕ) :
    let S := board r
    Free S ∧ Free Q ∧ Q.card = 4 ∧ S.card = 4*(r+1) ∧ (sums S Q).card = 8*r+9 ∧
    (singles S Q).card = 4 ∧ survivors S Q = tower r ∧ recover S Q = tower r ∧
    (tower r).card = 4*r ∧ (sums (tower r) Q).card = 2*(tower r).card ∧
    ∀ U ⊆ S, (sums U Q).card = 2*U.card → U ⊆ tower r ∧ (singles S Q).card ≤ S.card-U.card := by
  have ft : Free Q := Level.layer_free 0 eight_sums.1
  have n : Q.card = 4 := (Level.layer_card 0 rows).trans nine_sums.2.1
  obtain ⟨h,free,cr,e⟩ := tower_data r
  let P := Level.layer (3^r) rows
  have fp : Free P := Level.layer_free _ eight_sums.1
  have np : P.card = 4 := (Level.layer_card _ rows).trans nine_sums.2.1
  have bp : (sums P Q).card = 9 := (Level.layer_sums _ rows rows).trans nine_sums.2.2.2.1
  have out : Retains P Q ∅ := by
    have bad : (sums P Q).card ≠ 2*P.card := by omega
    have et : Q = square 0 Level.A Level.B := Level.axes.2
    rw [et] at bad ⊢
    exact discard_small fp 0 Level.axes.1 np.le bad
  have full := Retains.join free fp ft (by omega) (h.apart rows) (h.outputs rows)
    (keep_all e) out
  rw [union_empty] at full
  have ap : Free (board r) := h.free_union free eight_sums.1
  have total : (board r).card = 4*(r+1) := by
    rw [board,card_union_of_disjoint (h.apart rows),cr,Level.layer_card,nine_sums.2.1]
    omega
  have count : (sums (board r) Q).card = 8*r+9 := by
    change (sums (tower r ∪ P) Q).card = _
    have dj : Disjoint (sums (tower r) Q) (sums P Q) := h.outputs rows
    rw [union_sums,card_union_of_disjoint dj,bp,e,cr]
    omega
  have ax := axes.mp Level.axes.1
  have sq : Q = square 0 Level.A Level.B := Level.axes.2
  obtain ⟨sub,_,_,cost,eq,great,_⟩ := square_pass _ _ ap _ _ _ sq ax
  have same : survivors (board r) Q = tower r :=
    Subset.antisymm (full.greatest _ sub eq) (great _ full.sub e)
  have four : (singles (board r) Q).card = 4 := by
    rw [same,cr,total] at cost
    have upper := (singleton_bound _ _ ap ft n).2
    omega
  have test := (test_correct Q).mpr ⟨_,_,_,sq,ax⟩
  have got : recover (board r) Q = tower r := by rw [recover,ite_eq_left test,same]
  refine ⟨ap,ft,n,total,count,four,same,got,cr,e,?_⟩
  intro U sub ok
  have inc := full.greatest U sub ok
  have := card_le_card inc
  exact ⟨inc,by omega⟩

theorem twenty_four :
    let S := board 5
    Free S ∧ Free Q ∧ Q.card = 4 ∧ S.card = 24 ∧ (sums S Q).card = 49 ∧
    (singles S Q).card = 4 ∧ recover S Q = tower 5 ∧ (recover S Q).card = 20 ∧
    5*(singles S Q).card < S.card ∧ 20*((sums S Q).card-2*S.card) < S.card ∧
    6*(singles S Q).card = S.card ∧ 24*((sums S Q).card-2*S.card) = S.card := by
  obtain ⟨ap,ft,n,sz,count,four,_,got,c,_⟩ := exact_family 5
  refine ⟨ap,ft,n,sz,count,four,got,by rw [got]; exact c,?_⟩
  omega

theorem twenty :
    let S := board 4
    Free S ∧ Free Q ∧ Q.card = 4 ∧ S.card = 20 ∧ (sums S Q).card = 41 ∧
    5*(singles S Q).card = S.card ∧ 20*((sums S Q).card-2*S.card) = S.card ∧
    (recover S Q).card = 16 := by
  obtain ⟨ap,ft,n,sz,count,four,_,got,c,_⟩ := exact_family 4
  refine ⟨ap,ft,n,sz,count,?_,?_,by rw [got];exact c⟩ <;> omega

end AbelianFour.Stability.Recognition
