import Init

/- A six-element obstruction to Konyagin and Lev, §5.2, Conjecture 2.
   Coordinates are integers. Positions in the four quantifiers may repeat. -/
namespace SixModel
set_option autoImplicit false

abbrev I := Fin 6
abbrev Vec (d : Nat) := Fin d → Int
abbrev Model (d : Nat) := I → Vec d

def label (i : I) : Int :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else
  if i = 3 then 5 else if i = 4 then 10 else 16

def Iso {d : Nat} (F : Model d) : Prop :=
  (∀ i j, F i = F j → i = j) ∧
  ∀ i j k l, label i + label j = label k + label l ↔
    ∀ t, F i t + F j t = F k t + F l t

noncomputable def dot (d : Nat) (a x : Vec d) : Int :=
  Nat.rec (motive := fun n => Vec n → Vec n → Int)
    (fun _ _ => 0)
    (fun _ rest u v => u 0 * v 0 + rest (fun i => u i.succ) (fun i => v i.succ))
    d a x

/-- No nontrivial affine equation. The positive witness below has a unit minor,
    and every larger dimensional model has an explicit integer equation. -/
def Spans {d : Nat} (F : Model d) : Prop :=
  ∀ (a : Vec d) (b : Int), (∀ i, dot d a (F i) = b) → ∀ t, a t = 0

def RankTwo : Prop :=
  (∃ F : Model 2, Iso F ∧ Spans F) ∧
  ∀ (d : Nat) (F : Model d), Iso F → Spans F → d ≤ 2

def Box (F : Model 2) (a b : Nat) : Prop :=
  ∀ i, 0 ≤ F i 0 ∧ F i 0 ≤ (2 : Int)^a ∧
       0 ≤ F i 1 ∧ F i 1 ≤ (2 : Int)^b

theorem distinct : ∀ i j : I, label i = label j → i = j := by decide +kernel

/- The translation by (1,1) puts both coordinates between zero and three. -/
def plane (i : I) (t : Fin 2) : Int :=
  let p : Int × Int :=
    if i = 0 then (2, 0) else if i = 1 then (0, 1) else if i = 2 then (1, 1) else
    if i = 3 then (2, 1) else if i = 4 then (2, 2) else (3, 3)
  if t = 0 then p.1 else p.2

/- The second coordinate of a pair sum is a function of its original sum.
   The first then follows by the affine decoding identity. -/
private def height (s : Int) : Int :=
  if s ≤ 0 then 0 else if s ≤ 5 then 1 else if s ≤ 10 then 2 else
  if s ≤ 16 then 3 else if s ≤ 21 then 4 else if s ≤ 26 then 5 else 6

private theorem height_sum : ∀ i j : I,
    plane i 1 + plane j 1 = height (label i + label j) := by decide +kernel

private theorem decode : ∀ i : I, plane i 0 + 5 * plane i 1 = label i + 2 := by
  decide +kernel

theorem plane_iso : Iso plane := by
  constructor
  · intro i j he
    apply distinct
    have hi := decode i
    rw [he] at hi
    have hj := decode j
    omega
  · intro i j k l
    have hi := decode i
    have hj := decode j
    have hk := decode k
    have hl := decode l
    constructor
    · intro he
      have hy : plane i 1 + plane j 1 = plane k 1 + plane l 1 := by
        rw [height_sum, height_sum, he]
      exact Fin.forall_fin_two.mpr ⟨by omega, hy⟩
    · intro he
      have hx := he 0
      have hy := he 1
      omega

theorem unit_minor :
    (plane 3 0 - plane 2 0) * (plane 4 1 - plane 2 1) -
    (plane 3 1 - plane 2 1) * (plane 4 0 - plane 2 0) = 1 := by decide

theorem plane_spans : Spans plane := by
  intro a b h
  have h₂ : a 0 * 1 + (a 1 * 1 + 0) = b := h 2
  have h₃ : a 0 * 2 + (a 1 * 1 + 0) = b := h 3
  have h₄ : a 0 * 2 + (a 1 * 2 + 0) = b := h 4
  exact Fin.forall_fin_two.mpr ⟨by omega, by omega⟩

/- Three progressions determine any additive coordinate from positions 2,3,4. -/
def Preserves (f : I → Int) : Prop :=
  ∀ i j k l, label i + label j = label k + label l → f i + f j = f k + f l

private theorem flat {f : I → Int} (h : Preserves f)
    (h₃ : f 3 = f 2) (h₄ : f 4 = f 2) : ∀ i, f i = f 2 := by
  have ha := h 1 3 2 2 (by decide)
  have hb := h 0 4 3 3 (by decide)
  have hc := h 2 5 4 4 (by decide)
  have cases₆ : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    decide +kernel
  intro i
  rcases cases₆ i with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem dot_succ (n : Nat) (a x : Vec (n+1)) :
    dot (n+1) a x = a 0 * x 0 + dot n (fun i => a i.succ) (fun i => x i.succ) := rfl

private theorem dot_pair (d : Nat) (a x y z w : Vec d)
    (h : ∀ t, x t + y t = z t + w t) :
    dot d a x + dot d a y = dot d a z + dot d a w := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have hh : a 0 * (x 0 + y 0) = a 0 * (z 0 + w 0) := congrArg (a 0 * ·) (h 0)
    rw [Int.mul_add, Int.mul_add] at hh
    have ht := ih (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ)
      (fun i => z i.succ) (fun i => w i.succ) (fun i => h i.succ)
    simp only [dot_succ]
    omega

/- A normal to two differences. A nonzero minor gives the cross product.
   When this minor vanishes, use a normal supported on its two columns. -/
private theorem normal (x y z u v w : Int) :
    ∃ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      a*x + (b*y + c*z) = 0 ∧ a*u + (b*v + c*w) = 0 := by
  by_cases hm : x*v - y*u = 0
  · by_cases h : y ≠ 0 ∨ x ≠ 0
    · refine ⟨y, -x, 0, by omega, ?_, ?_⟩
      · rw [Int.neg_mul, Int.zero_mul, Int.mul_comm y x]
        omega
      · rw [Int.neg_mul, Int.zero_mul]
        omega
    · by_cases k : v ≠ 0 ∨ u ≠ 0
      · refine ⟨v, -u, 0, by omega, ?_, ?_⟩
        · rw [Int.neg_mul, Int.zero_mul, Int.mul_comm v x, Int.mul_comm u y]
          omega
        · rw [Int.neg_mul, Int.zero_mul, Int.mul_comm v u]
          omega
      · refine ⟨1, 0, 0, by decide, ?_, ?_⟩ <;> simp only [Int.one_mul, Int.zero_mul] <;> omega
  · refine ⟨y*w - z*v, z*u - x*w, x*v - y*u, Or.inr (Or.inr hm), ?_, ?_⟩ <;>
      simp only [Int.sub_mul, Int.mul_assoc] <;>
      simp only [Int.mul_left_comm, Int.mul_comm] <;> omega

private def cons {n : Nat} (a : Int) (s : Vec n) : Vec (n+1) :=
  fun i => Fin.cases (motive := fun _ => Int) a s i

private def coeff (n : Nat) (a b c : Int) : Vec (n+3) :=
  cons a (cons b (cons c (fun _ : Fin n => 0)))

private def oneIdx (n : Nat) : Fin (n+3) := (0 : Fin (n+2)).succ
private def twoIdx (n : Nat) : Fin (n+3) := (0 : Fin (n+1)).succ.succ

private theorem dot_zero (d : Nat) (x : Vec d) : dot d (fun _ => 0) x = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [dot_succ, Int.zero_mul, Int.zero_add, ih]

private theorem dot_three {n : Nat} (a b c : Int) (x : Vec (n+3)) :
    dot (n+3) (coeff n a b c) x =
      a * x 0 + (b * x (oneIdx n) + c * x (twoIdx n)) := by
  change a * x 0 + (b * x (oneIdx n) + (c * x (twoIdx n) +
    dot n (fun _ => 0) (fun i => x i.succ.succ.succ))) = _
  rw [dot_zero, Int.add_zero]

private theorem dot_equal {n : Nat} {a b c : Int} (x y : Vec (n+3))
    (h : a * (x 0 - y 0) + (b * (x (oneIdx n) - y (oneIdx n)) +
      c * (x (twoIdx n) - y (twoIdx n))) = 0) :
    dot (n+3) (coeff n a b c) x = dot (n+3) (coeff n a b c) y := by
  rw [dot_three, dot_three]
  simp only [Int.mul_sub] at h
  omega

theorem hyperplane (n : Nat) (F : Model (n+3)) (h : Iso F) :
    ∃ a : Vec (n+3), (∃ t, a t ≠ 0) ∧ ∃ b : Int, ∀ i, dot (n+3) a (F i) = b := by
  obtain ⟨a, b, c, hn, h₃, h₄⟩ := normal
    (F 3 0 - F 2 0) (F 3 (oneIdx n) - F 2 (oneIdx n)) (F 3 (twoIdx n) - F 2 (twoIdx n))
    (F 4 0 - F 2 0) (F 4 (oneIdx n) - F 2 (oneIdx n)) (F 4 (twoIdx n) - F 2 (twoIdx n))
  refine ⟨coeff n a b c, ?_, dot (n+3) (coeff n a b c) (F 2), ?_⟩
  · rcases hn with ha | hb | hc
    · exact ⟨0, ha⟩
    · exact ⟨oneIdx n, hb⟩
    · exact ⟨twoIdx n, hc⟩
  · have hp : Preserves (fun i => dot (n+3) (coeff n a b c) (F i)) := by
      intro i j k l he
      exact dot_pair (n+3) (coeff n a b c) (F i) (F j) (F k) (F l) ((h.2 i j k l).mp he)
    exact flat hp (dot_equal (F 3) (F 2) h₃) (dot_equal (F 4) (F 2) h₄)

theorem rank_two : RankTwo := by
  refine ⟨⟨plane, plane_iso, plane_spans⟩, ?_⟩
  intro d
  match d with
  | 0 | 1 | 2 => intro _ _ _; decide
  | n+3 =>
    intro F h hs
    obtain ⟨a, ⟨t, ht⟩, b, hb⟩ := hyperplane n F h
    exact False.elim (ht (hs a b hb t))

/- Only the three extreme positions matter. Seven times each of the two
   successive differences is trapped in [-6,6], even without reflection. -/
theorem narrow (f : I → Int) (h : Preserves f) (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ 2) :
    ∀ i, f i = f 2 := by
  have ha := h 1 3 2 2 (by decide)
  have hb := h 0 4 3 3 (by decide)
  have hc := h 2 5 4 4 (by decide)
  have hu : 7 * (f 3 - f 2) = 2 * f 0 + f 5 - 3 * f 1 := by omega
  have hv : 7 * (f 4 - f 3) = 2 * f 5 + f 1 - 3 * f 0 := by omega
  have b₀ := bounds 0
  have b₁ := bounds 1
  have b₅ := bounds 5
  have h₃ : f 3 = f 2 := by omega
  have h₄ : f 4 = f 2 := by omega
  exact flat h h₃ h₄

/- Eighteen different sums must still be distinguishable. The proof uses
   just the reflected implication for these representatives. -/
private def reps : List (I × I) :=
  [(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (2,2), (2,3), (3,3),
   (1,4), (2,4), (3,4), (0,5), (1,5), (4,4), (3,5), (4,5), (5,5)]

private theorem separate : reps.Pairwise (fun p q =>
    label p.1 + label p.2 ≠ label q.1 + label q.2) := by decide +kernel

theorem no_scalar (f : I → Int) (bounds : ∀ i, 0 ≤ f i ∧ f i ≤ 8)
    (reflects : ∀ i j k l, f i + f j = f k + f l → label i + label j = label k + label l) :
    False := by
  let s : I × I → Nat := fun p => (f p.1 + f p.2).toNat
  have hn : (reps.map s).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    refine separate.imp ?_
    intro p q different equal
    apply different
    apply reflects p.1 p.2 q.1 q.2
    change (f p.1 + f p.2).toNat = (f q.1 + f q.2).toNat at equal
    have hp := bounds p.1
    have hp' := bounds p.2
    have hq := bounds q.1
    have hq' := bounds q.2
    omega
  have sub : reps.map s ⊆ List.range 17 := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    apply List.mem_range.mpr
    change (f p.1 + f p.2).toNat < 17
    have hp := bounds p.1
    have hp' := bounds p.2
    omega
  have small := hn.length_le_of_subset sub
  rw [List.length_map, List.length_range] at small
  exact (by decide : ¬ reps.length ≤ 17) small

private theorem thin (F : Model 2) (h : Iso F) (u v : Fin 2)
    (cover : ∀ t : Fin 2, t = u ∨ t = v)
    (hu : ∀ i, 0 ≤ F i u ∧ F i u ≤ 2) (hv : ∀ i, 0 ≤ F i v ∧ F i v ≤ 8) :
    False := by
  have hp : Preserves (fun i => F i u) := fun i j k l e => (h.2 i j k l).mp e u
  have hc := narrow _ hp hu
  apply no_scalar (fun i => F i v) hv
  intro i j k l e
  apply (h.2 i j k l).mpr
  intro t
  rcases cover t with ht | ht
  · rw [ht, hc i, hc j, hc k, hc l]
  · rw [ht]
    exact e

private theorem pow_one (a : Nat) (h : a ≤ 1) : (2 : Int)^a ≤ 2 := by
  have ho : a = 0 ∨ a = 1 := by omega
  rcases ho with rfl | rfl <;> decide

private theorem pow_three (a : Nat) (h : a ≤ 3) : (2 : Int)^a ≤ 8 := by
  have ho : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem cost_lower (F : Model 2) (a b : Nat) (h : Iso F) (hb : Box F a b) :
    4 ≤ a+b := by
  by_cases hsmall : a+b ≤ 3
  · have ha := pow_three a (by omega)
    have hc := pow_three b (by omega)
    have either : a ≤ 1 ∨ b ≤ 1 := by omega
    exfalso
    rcases either with h₀ | h₁
    · have ht := pow_one a h₀
      exact thin F h 0 1 (by decide)
        (fun i => ⟨(hb i).1, Int.le_trans (hb i).2.1 ht⟩)
        (fun i => ⟨(hb i).2.2.1, Int.le_trans (hb i).2.2.2 hc⟩)
    · have ht := pow_one b h₁
      exact thin F h 1 0 (by decide)
        (fun i => ⟨(hb i).2.2.1, Int.le_trans (hb i).2.2.2 ht⟩)
        (fun i => ⟨(hb i).1, Int.le_trans (hb i).2.1 ha⟩)
  · omega

theorem exact_cost : (Iso plane ∧ Box plane 2 2) ∧
    ∀ (F : Model 2) (a b : Nat), Iso F → Box F a b → 4 ≤ a+b :=
  ⟨⟨plane_iso, by unfold Box; decide +kernel⟩, cost_lower⟩

theorem counterexample :
    (∀ i j : I, label i = label j → i = j) ∧ RankTwo ∧
    ¬ ∃ (F : Model 2) (a b : Nat), Iso F ∧ Box F a b ∧ a+b ≤ 6-2-1 := by
  refine ⟨distinct, rank_two, ?_⟩
  rintro ⟨F, a, b, h, hb, small⟩
  have large := cost_lower F a b h hb
  omega

end SixModel
