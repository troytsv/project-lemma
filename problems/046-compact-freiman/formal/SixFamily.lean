import SixModel

/- Independent points over the six labels. Newest point and axis come first. -/
namespace SixFamily
open SixModel (Vec dot)
set_option autoImplicit false

variable {n d : Nat}

def push {α : Type} (x : α) (v : Fin n → α) : Fin (n+1) → α :=
  fun i => Fin.cases (motive := fun _ => α) x v i

private theorem push_zero {α : Type} (x : α) (v : Fin n → α) : push x v 0 = x := rfl
private theorem push_succ {α : Type} (x : α) (v : Fin n → α) (i : Fin n) :
    push x v i.succ = v i := rfl

noncomputable def top (k : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) 16 (fun _ m => 2*m+1) k

noncomputable def points (k : Nat) : Fin (6+k) → Int :=
  Nat.rec (motive := fun j => Fin (6+j) → Int)
    SixModel.label (fun j a => push (2 * top j + 1) a) k

theorem step (k : Nat) : points (k+1) = push (2 * top k + 1) (points k) := rfl

def Models (A : Fin n → Int) (F : Fin n → Vec d) : Prop :=
  (∀ i j, F i = F j → i = j) ∧
  ∀ i j k l, A i + A j = A k + A l ↔ ∀ t, F i t + F j t = F k t + F l t

def Spans (F : Fin n → Vec d) : Prop :=
  ∀ (a : Vec d) (b : Int), (∀ i, dot d a (F i) = b) → ∀ t, a t = 0

def Box (F : Fin n → Vec d) (e : Fin d → Nat) : Prop :=
  ∀ i t, 0 ≤ F i t ∧ F i t ≤ (2 : Int)^(e t)

noncomputable def cost (d : Nat) (e : Fin d → Nat) : Nat :=
  Nat.rec (motive := fun j => (Fin j → Nat) → Nat)
    (fun _ => 0) (fun _ rest a => a 0 + rest (fun i => a i.succ)) d e

private theorem interval (k : Nat) :
    (∀ i, 0 ≤ points k i ∧ points k i ≤ top k) ∧
    (∀ i j, points k i = points k j → i = j) := by
  induction k with
  | zero =>
    change (∀ i, 0 ≤ SixModel.label i ∧ SixModel.label i ≤ 16) ∧ _
    exact ⟨by decide +kernel, SixModel.distinct⟩
  | succ k ih =>
    have below (i) := ih.1 i
    have nonneg := below ⟨0, by omega⟩
    rw [step, show top (k+1) = 2 * top k + 1 from rfl]
    constructor
    · refine Fin.forall_fin_succ.mpr ⟨?_, ?_⟩
      · rw [push_zero]
        omega
      · intro i
        rw [push_succ]
        have hi := below i
        omega
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · rename_i y
        rw [push_zero, push_succ]
        have hy := below y
        omega
      · rename_i x
        rw [push_zero, push_succ]
        have hx := below x
        omega
      · rename_i x y
        exact fun eq => congrArg Fin.succ (ih.2 x y eq)

theorem largest (k : Nat) :
    (∀ i, 0 ≤ points k i ∧ points k i ≤ top k) ∧ ∃ i, points k i = top k := by
  refine ⟨(interval k).1, ?_⟩
  cases k with
  | zero => exact ⟨5, rfl⟩
  | succ k => exact ⟨0, rfl⟩

theorem first_apex : points 1 0 = 33 := rfl

theorem distinct (k : Nat) : ∀ i j, points k i = points k j → i = j := (interval k).2

def cone (F : Fin n → Vec d) : Fin (n+1) → Vec (d+1) :=
  push (push 1 (fun _ => 0)) (fun i => push 0 (F i))

private theorem same {P Q R : Prop} (h : P ↔ R) (q : Q) : P ↔ Q ∧ R :=
  ⟨fun p => ⟨q, h.mp p⟩, fun t => h.mpr t.2⟩

private theorem apart {P Q R : Prop} (hp : ¬ P) (hq : ¬ Q) : P ↔ Q ∧ R :=
  ⟨fun p => False.elim (hp p), fun t => False.elim (hq t.1)⟩

/- The tag adds to 0, 1 or 2, corresponding to three disjoint scalar ranges.
   Commuting a mixed pair once reduces all ordered pairs to these three kinds. -/
private theorem extend {A : Fin n → Int} {F : Fin n → Vec d} {M : Int}
    (bound : ∀ i, 0 ≤ A i ∧ A i ≤ M) (inj : ∀ i j, A i = A j → i = j)
    (h : Models A F) : Models (push (2*M+1) A) (cone F) := by
  let H := 2*M+1
  have swap (i) : A i + H = H + A i := Int.add_comm _ _
  have mix (i j) : H + A i = H + A j ↔ ∀ t, F i t = F j t := by
    constructor
    · intro e
      rw [inj i j (Int.add_left_cancel e)]
      exact fun _ => rfl
    · intro e
      rw [h.1 i j (funext e)]
  have om (i j k) : A i + A j ≠ H + A k := by
    have hi := bound i
    have hj := bound j
    have hk := bound k
    omega
  have od (i j) : A i + A j ≠ H + H := by
    have hi := bound i
    have hj := bound j
    omega
  have md (i) : H + A i ≠ H + H := by
    have hi := bound i
    omega
  have sums : ∀ i j k l,
      push H A i + push H A j = push H A k + push H A l ↔
      ∀ t, cone F i t + cone F j t = cone F k t + cone F l t := by
    intro i j k l
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      cases k using Fin.cases <;> cases l using Fin.cases <;>
      simp only [cone, push_zero, push_succ, Fin.forall_fin_succ, Int.zero_add, Int.add_zero, swap]
    all_goals
      first
      | exact same (h.2 _ _ _ _) True.intro
      | exact same (mix _ _) True.intro
      | exact ⟨fun _ => ⟨True.intro, fun _ => True.intro⟩, fun _ => True.intro⟩
      | exact ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
      | exact apart (om _ _ _) (by decide)
      | exact apart (od _ _) (by decide)
      | exact apart (md _) (by decide)
      | exact apart (Ne.symm (om _ _ _)) (by decide)
      | exact apart (Ne.symm (od _ _)) (by decide)
      | exact apart (Ne.symm (md _)) (by decide)
  refine ⟨?_, sums⟩
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · have bad : (1 : Int) = 0 := congrFun e 0
    omega
  · have bad : (0 : Int) = 1 := congrFun e 0
    omega
  · rename_i x y
    exact congrArg Fin.succ (h.1 x y (funext fun t => congrFun e t.succ))

private theorem restrict {A : Fin n → Int} {F : Fin (n+1) → Vec d} {H : Int}
    (h : Models (push H A) F) : Models A (fun i => F i.succ) :=
  ⟨fun i j e => Fin.succ_inj.mp (h.1 i.succ j.succ e),
   fun i j k l => h.2 i.succ j.succ k.succ l.succ⟩

/- At 32 the new point plus zero would coincide with 16+16. -/
theorem fails_at_32 : ¬ Models (push 32 SixModel.label) (cone SixModel.plane) := by
  intro h
  have bad : (1 : Int) + 0 = 0 + 0 := (h.2 0 1 6 6).mp (by decide) 0
  omega

private def tail (x : Vec (d+1)) : Vec d := fun i => x i.succ

private theorem zeros (x : Vec d) :
    dot d (fun _ => 0) x = 0 ∧ dot d x (fun _ => 0) = 0 := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hl := (ih (tail x)).1
    have hr := (ih (tail x)).2
    constructor
    · change 0 * x 0 + dot n (fun _ => 0) (tail x) = 0
      rw [hl, Int.zero_mul, Int.add_zero]
    · change x 0 * 0 + dot n (tail x) (fun _ => 0) = 0
      rw [hr, Int.mul_zero, Int.add_zero]

private theorem cone_spans (o : Fin n) {F : Fin n → Vec d} (h : Spans F) :
    Spans (cone F) := by
  intro a b eq
  have old (i : Fin n) : dot d (tail a) (F i) = b := by
    have at_i : a 0 * 0 + dot d (tail a) (F i) = b := eq i.succ
    rwa [Int.mul_zero, Int.zero_add] at at_i
  have vanish := h (tail a) b old
  refine Fin.forall_fin_succ.mpr ⟨?_, vanish⟩
  have hb := old o
  rw [show tail a = (fun _ => 0) from funext vanish, (zeros (F o)).1] at hb
  have apex : a 0 * 1 + dot d (tail a) (fun _ => 0) = b := eq 0
  rw [Int.mul_one, (zeros (tail a)).2] at apex
  omega

private theorem cone_box {F : Fin n → Vec d} {e : Fin d → Nat} (h : Box F e) :
    Box (cone F) (push 0 e) := by
  unfold Box
  refine Fin.forall_fin_succ.mpr ⟨Fin.forall_fin_succ.mpr ⟨?_, ?_⟩, ?_⟩
  · change (0 : Int) ≤ 1 ∧ (1 : Int) ≤ (2 : Int)^(0 : Nat)
    decide
  · intro j
    change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ (2 : Int)^(e j)
    exact ⟨by decide, Int.pow_nonneg (by decide)⟩
  · intro i
    refine Fin.forall_fin_succ.mpr ⟨?_, h i⟩
    change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ (2 : Int)^(0 : Nat)
    decide

theorem attained (k : Nat) :
    ∃ (F : Fin (6+k) → Vec (2+k)) (e : Fin (2+k) → Nat),
      Models (points k) F ∧ Spans F ∧ Box F e ∧ cost (2+k) e = 4 := by
  induction k with
  | zero =>
    refine ⟨SixModel.plane, fun _ => 2, SixModel.plane_iso, SixModel.plane_spans, ?_, rfl⟩
    change ∀ i t, 0 ≤ SixModel.plane i t ∧ SixModel.plane i t ≤ (2 : Int)^(2 : Nat)
    decide +kernel
  | succ k ih =>
    obtain ⟨F, e, good, full, fits, bill⟩ := ih
    refine ⟨cone F, push 0 e, extend (interval k).1 (distinct k) good,
      cone_spans (n := 6+k) (d := 2+k) ⟨0, by omega⟩ full, cone_box fits, ?_⟩
    change 0 + cost (2+k) e = 4
    rw [Nat.zero_add, bill]

/- Eliminate one coordinate and one equation without division. A nonzero
   tail solution b lifts to (-b·p', p₀ b), where p is the pivot row. -/
private theorem eliminate (s t : Int) (a x y : Vec d) :
    dot d a (fun i => s * x i - t * y i) =
    dot d (fun i => s * a i) x - t * dot d a y := by
  induction d with
  | zero =>
    change (0 : Int) = 0 - t*0
    rw [Int.mul_zero, Int.sub_zero]
  | succ n ih =>
    have recEq := ih (tail a) (tail x) (tail y)
    change a 0 * (s * x 0 - t * y 0) +
        dot n (tail a) (fun i => s * tail x i - t * tail y i) =
      (s * a 0 * x 0 + dot n (fun i => s * tail a i) (tail x)) -
        t * (a 0 * y 0 + dot n (tail a) (tail y))
    rw [recEq, Int.mul_sub (a 0), Int.mul_add t, Int.mul_assoc s (a 0) (x 0),
      Int.mul_left_comm (a 0) s (x 0), Int.mul_left_comm (a 0) t (y 0)]
    omega

private def delta (x y : Vec d) : Vec d := fun i => x i - y i

private theorem difference (a x y : Vec d) :
    dot d a (delta x y) = dot d a x - dot d a y := by
  have e := eliminate 1 1 a x y
  simp only [Int.one_mul] at e
  exact e

private theorem kernel (rows : List (Vec d)) (small : rows.length < d) :
    ∃ a : Vec d, (∃ i, a i ≠ 0) ∧ ∀ x ∈ rows, dot d a x = 0 := by
  classical
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases pivot : ∃ p ∈ rows, p 0 ≠ 0
    · obtain ⟨p, mem, hp⟩ := pivot
      obtain ⟨l, r, rfl⟩ := List.append_of_mem mem
      let red : Vec (n+1) → Vec n := fun x i => p 0 * x i.succ - x 0 * p i.succ
      have short : ((l ++ r).map red).length < n := by
        simp only [List.length_map, List.length_append, List.length_cons] at small ⊢
        omega
      obtain ⟨b, ⟨j, hj⟩, sol⟩ := ih _ short
      refine ⟨push (-dot n b (tail p)) (fun i => p 0 * b i),
        ⟨j.succ, Int.mul_ne_zero hp hj⟩, ?_⟩
      intro x hx
      have zero : dot n b (red x) = 0 := by
        by_cases he : x = p
        · rw [he, show red p = (fun _ => 0) from funext fun _ => Int.sub_eq_zero.mpr rfl]
          exact (zeros b).2
        · apply sol
          refine List.mem_map.mpr ⟨x, ?_, rfl⟩
          rw [List.mem_append, List.mem_cons] at hx
          apply List.mem_append.mpr
          rcases hx with hl | hr
          · exact Or.inl hl
          · exact Or.inr (hr.resolve_left he)
      have eq := eliminate (p 0) (x 0) b (tail x) (tail p)
      change dot n b (red x) = _ at eq
      change (-dot n b (tail p)) * x 0 + dot n (fun i => p 0 * b i) (tail x) = 0
      rw [Int.neg_mul, Int.mul_comm (dot n b (tail p)) (x 0)]
      omega
    · refine ⟨push 1 (fun _ => 0), ⟨0, ?_⟩, ?_⟩
      · change (1 : Int) ≠ 0
        decide
      · intro x hx
        have hz : x 0 = 0 := by
          by_cases e : x 0 = 0
          · exact e
          · exact False.elim (pivot ⟨x, hx, e⟩)
        change 1 * x 0 + dot n (fun _ => 0) (tail x) = 0
        rw [hz, (zeros (tail x)).1, Int.one_mul, Int.add_zero]

private theorem dot_sums {A : Fin n → Int} {F : Fin n → Vec d} (h : Models A F)
    (a : Vec d) (i j k l : Fin n) (e : A i + A j = A k + A l) :
    dot d a (F i) + dot d a (F j) = dot d a (F k) + dot d a (F l) := by
  have move : delta (F i) (F k) = delta (F l) (F j) := by
    funext t
    have p := (h.2 i j k l).mp e t
    unfold delta
    omega
  have q : dot d a (delta (F i) (F k)) = dot d a (delta (F l) (F j)) :=
    congrArg (dot d a) move
  rw [difference, difference] at q
  omega

/- Two differences for the six old labels, and one per new point. No
   independence or general position is assumed of these rows. -/
private theorem directions (k : Nat) (F : Fin (6+k) → Vec d) (h : Models (points k) F) :
    ∃ rows : List (Vec d), rows.length = 2+k ∧
      ∀ a : Vec d, (∀ x ∈ rows, dot d a x = 0) → ∃ b, ∀ i, dot d a (F i) = b := by
  induction k with
  | zero =>
    change Models SixModel.label F at h
    refine ⟨[delta (F 3) (F 2), delta (F 4) (F 2)], rfl, ?_⟩
    intro a sol
    have u := sol (delta (F 3) (F 2)) List.mem_cons_self
    have v := sol (delta (F 4) (F 2)) (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [difference] at u v
    have e₁ := dot_sums h a 1 3 2 2 (by decide)
    have e₂ := dot_sums h a 0 4 3 3 (by decide)
    have e₃ := dot_sums h a 2 5 4 4 (by decide)
    have cases₆ : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
      by decide +kernel
    refine ⟨dot d a (F 2), ?_⟩
    intro i
    rcases cases₆ i with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | succ k ih =>
    rw [step] at h
    obtain ⟨rows, sz, old⟩ := ih (fun i => F i.succ) (restrict h)
    let i₀ : Fin (6+k) := ⟨0, by omega⟩
    refine ⟨delta (F 0) (F i₀.succ) :: rows, ?_, ?_⟩
    · rw [List.length_cons, sz]
      exact Nat.add_assoc 2 k 1
    · intro a sol
      obtain ⟨b, hb⟩ := old a (fun x hx => sol x (List.mem_cons_of_mem _ hx))
      refine ⟨b, Fin.forall_fin_succ.mpr ⟨?_, hb⟩⟩
      have head := sol (delta (F 0) (F i₀.succ)) List.mem_cons_self
      rw [difference] at head
      have eq : dot d a (F i₀.succ) = b := hb i₀
      omega

theorem rank_upper (k d : Nat) (F : Fin (6+k) → Vec d)
    (iso : Models (points k) F) (full : Spans F) : d ≤ 2+k := by
  by_cases hg : 2+k < d
  · obtain ⟨rows, sz, forced⟩ := directions k F iso
    obtain ⟨a, ⟨i, hi⟩, h⟩ := kernel rows (by omega)
    obtain ⟨b, hb⟩ := forced a h
    exact False.elim (hi (full a b hb i))
  · omega

/- The six-point lower bound only needs that at most one coordinate
   can have exponent at least two, regardless of ambient dimension. -/
private theorem charges (e : Fin d → Nat) :
    (∀ i, e i ≤ cost d e) ∧
    (∀ i j, i ≠ j → e i + e j ≤ cost d e) := by
  induction d with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let r := fun i : Fin n => e i.succ
    have one (i : Fin n) : e i.succ ≤ cost n r := (ih r).1 i
    rw [show cost (n+1) e = e 0 + cost n r from rfl]
    constructor
    · intro i
      cases i using Fin.cases
      · omega
      · rename_i j
        have hj := one j
        omega
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact False.elim (ne rfl)
      · rename_i y
        have hy := one y
        omega
      · rename_i x
        have hx := one x
        omega
      · rename_i x y
        have both : e x.succ + e y.succ ≤ cost n r :=
          (ih r).2 x y (fun he => ne (congrArg Fin.succ he))
        omega

private theorem first_six (k : Nat) (e : Fin d → Nat) (F : Fin (6+k) → Vec d)
    (iso : Models (points k) F) (b : Box F e) :
    ∃ G : SixModel.Model d, SixModel.Iso G ∧ Box G e := by
  induction k with
  | zero => exact ⟨F, iso, b⟩
  | succ k ih =>
    rw [step] at iso
    exact ih (fun i => F i.succ) (restrict iso) (fun i => b i.succ)

private theorem pow_small (a : Nat) (h : a ≤ 1) : (2 : Int)^a ≤ 2 := by
  have c : a = 0 ∨ a = 1 := by omega
  rcases c with rfl | rfl <;> decide

private theorem pow_max (a : Nat) (h : a ≤ 3) : (2 : Int)^a ≤ 8 := by
  have c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases c with rfl | rfl | rfl | rfl <;> decide

theorem cost_lower (k : Nat) (F : Fin (6+k) → Vec (2+k)) (e : Fin (2+k) → Nat)
    (iso : Models (points k) F) (b : Box F e) : 4 ≤ cost (2+k) e := by
  by_cases small : cost (2+k) e ≤ 3
  · obtain ⟨G, h, fits⟩ := first_six k e F iso b
    obtain ⟨j, alone⟩ : ∃ j, ∀ t, t ≠ j → e t ≤ 1 := by
      by_cases big : ∃ i, 1 < e i
      · obtain ⟨i, hi⟩ := big
        refine ⟨i, ?_⟩
        intro t ne
        have both := (charges e).2 t i ne
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro t _
        have ht : ¬ 1 < e t := fun p => big ⟨t, p⟩
        omega
    have cap := pow_max (e j) (Nat.le_trans ((charges e).1 j) small)
    exfalso
    apply SixModel.no_scalar (fun i => G i j)
      (fun i => ⟨(fits i j).1, Int.le_trans (fits i j).2 cap⟩)
    intro p q r s eq
    apply (h.2 p q r s).mpr
    intro t
    by_cases sameAxis : t = j
    · rw [sameAxis]
      exact eq
    · have flat := SixModel.narrow (fun i => G i t)
        (fun i l u v he => (h.2 i l u v).mp he t)
        (fun i => ⟨(fits i t).1, Int.le_trans (fits i t).2 (pow_small _ (alone t sameAxis))⟩)
      rw [flat p, flat q, flat r, flat s]
  · omega

theorem family (k : Nat) :
    (∀ i j, points k i = points k j → i = j) ∧
    (∃ (F : Fin (6+k) → Vec (2+k)) (e : Fin (2+k) → Nat),
      Models (points k) F ∧ Spans F ∧ Box F e ∧ cost (2+k) e = 4) ∧
    (∀ (d : Nat) (F : Fin (6+k) → Vec d), Models (points k) F → Spans F → d ≤ 2+k) ∧
    (∀ (F : Fin (6+k) → Vec (2+k)) (e : Fin (2+k) → Nat),
      Models (points k) F → Box F e → 4 ≤ cost (2+k) e) ∧
    ¬ ∃ (F : Fin (6+k) → Vec (2+k)) (e : Fin (2+k) → Nat),
      Models (points k) F ∧ Box F e ∧ cost (2+k) e ≤ (6+k)-(2+k)-1 := by
  refine ⟨distinct k, attained k, rank_upper k, cost_lower k, ?_⟩
  rintro ⟨F, e, h, b, small⟩
  have lower := cost_lower k F e h b
  omega

end SixFamily
