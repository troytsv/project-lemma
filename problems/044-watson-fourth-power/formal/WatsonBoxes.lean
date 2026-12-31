import WatsonRect
import WatsonTagged

/- Watson's columns are the six unordered pairs of ordinary letters.
   A choice along every edge determines all its signs inside one box. -/
namespace WatsonBoxes
open WatsonRect WatsonTagged
set_option autoImplicit false
variable {k n : Nat}

abbrev Inside (e : Col k) (x : Word k) : Prop :=
  ∀ i, M (x i).castSucc (e i) = 1

def Alternates (e : Col k) (f : Word k → Bool) : Prop :=
  ∀ (x y : Word k) (p : Fin k), Inside e x → Inside e y →
    x p ≠ y p → (∀ i, i ≠ p → x i = y i) → f x ≠ f y

def Switch (a : Col k → Word k → Bool) : Prop :=
  ∀ e, Alternates e (a e)

def Permanent (a : Col k → Word k → Bool) (x : Word k) (b : Bool) : Prop :=
  ∀ e, Inside e x → a e x = b

/-- In each real column the ordinary rows form one edge. -/
theorem endpoints : ∀ e : Fin 6, ∃ l h : Fin 4, l < h ∧
    ∀ a : Fin 4, M a.castSucc e = 1 ↔ a = l ∨ a = h := by decide +kernel

/-- Allow the two words to agree anywhere, even everywhere. -/
theorem shared (x y : Word k) : ∃ e : Col k, Inside e x ∧ Inside e y := by
  have pair : ∀ a b : Fin 4, ∃ j : Fin 6, M a.castSucc j = 1 ∧ M b.castSucc j = 1 := by
    decide +kernel
  exact ⟨fun i => Classical.choose (pair (x i) (y i)),
    fun i => (Classical.choose_spec (pair (x i) (y i))).1,
    fun i => (Classical.choose_spec (pair (x i) (y i))).2⟩

private def prefixAt (a : Fin 4) (u : Word k) : Word (k + 1) :=
  Fin.cases (motive := fun _ => Fin 4) a u

private theorem recover (x : Word (k + 1)) : prefixAt (x 0) (tail x) = x := by
  funext i
  exact Fin.cases (motive := fun j => prefixAt (x 0) (tail x) j = x j)
    rfl (fun _ => rfl) i

private theorem distStep (x y : Word (k + 1)) :
    distance x y = (if x 0 = y 0 then 0 else 1) + distance (tail x) (tail y) := rfl

private theorem combine : ∀ (l r : Fin 4) (p q s : Bool),
    (q = s ↔ l = r) →
      (-1 : Int) ^ (if l = r then (0 : Nat) else 1) * (sign p * sign q) =
        sign p * sign s := by decide +kernel

/-- In a single column, fix the first letter, walk along the tail, then
    change the first letter if necessary. No relation between columns is used. -/
theorem walk (k : Nat) : ∀ (e : Col k) (f : Word k → Bool), Alternates e f →
    ∀ x y : Word k, Inside e x → Inside e y →
      (-1 : Int) ^ distance x y = sign (f x) * sign (f y) := by
  induction k with
  | zero =>
    intro e f _ x y _ _
    have h : x = y := funext fun i => Fin.elim0 i
    subst y
    change (1 : Int) = sign (f x) * sign (f x)
    cases f x <;> rfl
  | succ k ih =>
    intro e f step x y hx hy
    let c : Col k := fun i => e i.succ
    let g : Word k → Bool := fun u => f (prefixAt (x 0) u)
    have liftIn (u : Word k) (hu : Inside c u) : Inside e (prefixAt (x 0) u) :=
      Fin.cases (motive := fun i => M ((prefixAt (x 0) u) i).castSucc (e i) = 1)
        (hx 0) (fun i => hu i)
    have rest : Alternates c g := by
      intro u v p hu hv neq same
      apply step (prefixAt (x 0) u) (prefixAt (x 0) v) p.succ
        (liftIn u hu) (liftIn v hv) neq
      exact Fin.cases (motive := fun j =>
        j ≠ p.succ → prefixAt (x 0) u j = prefixAt (x 0) v j)
        (fun _ => rfl) (fun i h => same i (fun t => h (congrArg Fin.succ t)))
    have tx : Inside c (tail x) := fun i => hx i.succ
    have ty : Inside c (tail y) := fun i => hy i.succ
    have h := ih c g rest (tail x) (tail y) tx ty
    let z := prefixAt (x 0) (tail y)
    change (-1 : Int) ^ distance (tail x) (tail y) =
      sign (f (prefixAt (x 0) (tail x))) * sign (f z) at h
    rw [recover] at h
    have last : f z = f y ↔ x 0 = y 0 := by
      constructor
      · intro eq
        by_cases same : x 0 = y 0
        · exact same
        · have off : ∀ j : Fin (k + 1), j ≠ 0 → z j = y j :=
            Fin.cases (motive := fun j => j ≠ 0 → z j = y j)
              (fun bad => False.elim (bad rfl)) (fun _ _ => rfl)
          exact False.elim (step z y 0 (liftIn _ ty) hy same off eq)
      · intro same
        change f (prefixAt (x 0) (tail y)) = f y
        rw [same, recover]
    rw [distStep, Int.pow_add, h]
    exact combine (x 0) (y 0) (f x) (f z) (f y) last

theorem signs {a : Col k → Word k → Bool} (sw : Switch a)
    {x y : Word k} {b d : Bool} (hx : Permanent a x b) (hy : Permanent a y d) :
    (-1 : Int) ^ distance x y = sign b * sign d := by
  obtain ⟨e, u, v⟩ := shared x y
  rw [← hx e u, ← hy e v]
  exact walk k e (a e) (sw e) x y u v

/-- The input need only exhibit a constant choice separately for each word. -/
theorem bound {a : Col k → Word k → Bool} (sw : Switch a) (w : Fin n → Word k)
    (inj : ∀ i j, w i = w j → i = j) (fixed : ∀ i, ∃ b, Permanent a (w i) b) :
    n ≤ 2 ^ k :=
  WatsonTagged.bound w (fun i => Classical.choose (fixed i)) inj
    (fun i j => signs sw (Classical.choose_spec (fixed i)) (Classical.choose_spec (fixed j)))

/-- Encode a low endpoint by 0 and a high endpoint by 3. -/
def digit (e : Fin 6) (a : Fin 4) : Fin 4 :=
  if ∃ b : Fin 4, b < a ∧ M b.castSucc e = 1 then 3 else 0

private theorem separate : ∀ (e : Fin 6) (u v : Fin 4),
    M u.castSucc e = 1 → M v.castSucc e = 1 → u ≠ v → digit e u ≠ digit e v := by
  decide +kernel

private theorem stable : ∀ (e : Fin 6) (u : Fin 4),
    M u.castSucc e = 1 → (u = 0 ∨ u = 3) → digit e u = u := by decide +kernel

def paint (e : Col k) (x : Word k) : Word k := fun i => digit (e i) (x i)

private theorem painted (e : Col k) (x : Word k) : Extreme (paint e x) := by
  intro i
  change digit (e i) (x i) = 0 ∨ digit (e i) (x i) = 3
  unfold digit
  split
  · exact .inr rfl
  · exact .inl rfl

open Classical in
noncomputable def oddRule (e : Col k) (x : Word k) : Bool :=
  if Inside e x then oddThrees (paint e x) else false

theorem onBox {e : Col k} {x : Word k} (h : Inside e x) :
    oddRule e x = oddThrees (paint e x) := by
  unfold oddRule
  exact ite_eq_left h

theorem safe {e : Col k} {x : Word k} (h : oddRule e x = true) : Inside e x := by
  apply Classical.byContradiction
  intro no
  unfold oddRule at h
  rw [ite_eq_right no] at h
  contradiction

private theorem selfDist (x : Word k) : distance x x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [distStep, ite_eq_left (rfl : x 0 = x 0), ih]

private theorem oneDist (x y : Word k) (p : Fin k)
    (diff : x p ≠ y p) (same : ∀ i, i ≠ p → x i = y i) : distance x y = 1 := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    rw [distStep]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · have t : tail x = tail y := funext fun i => same i.succ (Fin.succ_ne_zero i)
      rw [ite_eq_right diff, t, selfDist]
    · have t : ∀ i, i ≠ q → tail x i = tail y i :=
        fun i hi => same i.succ (fun eq => hi (Fin.succ_inj.mp eq))
      rw [ite_eq_left (same 0 (Ne.symm (Fin.succ_ne_zero q))), ih (tail x) (tail y) q diff t]

theorem alternating (k : Nat) : Switch (k := k) oddRule := by
  intro e x y p hx hy diff same
  have d : paint e x p ≠ paint e y p := separate (e p) (x p) (y p) (hx p) (hy p) diff
  have t : ∀ i, i ≠ p → paint e x i = paint e y i :=
    fun i hi => congrArg (digit (e i)) (same i hi)
  have h := extremeSigns (painted e x) (painted e y)
  rw [oneDist _ _ p d t, Int.pow_one] at h
  have opp : ∀ b c : Bool, (-1 : Int) = sign b * sign c → b ≠ c := by decide +kernel
  rw [onBox hx, onBox hy]
  exact opp _ _ h

theorem permanentExtreme {x : Word k} (hx : Extreme x) :
    Permanent oddRule x (oddThrees x) := by
  intro e he
  have eq : paint e x = x := funext fun i => stable (e i) (x i) (he i) (hx i)
  rw [onBox he, eq]

-- If another word had a permanent status, prefix it to the extremal list.
private theorem exhausted {a : Col k → Word k → Bool} (sw : Switch a)
    (v : Fin (2 ^ k) → Word k) (inj : ∀ i j, v i = v j → i = j)
    (fixed : ∀ i, ∃ b, Permanent a (v i) b)
    {x : Word k} {b : Bool} (hx : Permanent a x b) : ∃ i, v i = x := by
  apply Classical.byContradiction
  intro missing
  let w : Fin (2 ^ k + 1) → Word k := Fin.cases (motive := fun _ => Word k) x v
  have distinct : ∀ i j, w i = w j → i = j := by
    intro i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨p, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> intro eq
    · rfl
    · exact False.elim (missing ⟨q, eq.symm⟩)
    · exact False.elim (missing ⟨p, eq⟩)
    · exact congrArg Fin.succ (inj p q eq)
  have allFixed : ∀ i, ∃ c, Permanent a (w i) c := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact ⟨b, hx⟩
    · exact fixed j
  exact Nat.not_succ_le_self _ (WatsonBoxes.bound sw w distinct allFixed)

/-- The odd choice has exactly the extreme words as permanent words,
    with their actual bits fixed by the number of threes. -/
theorem sharp (k : Nat) :
    Switch (k := k) oddRule ∧
    (∀ (e : Col k) (x : Word k), oddRule e x = true → Inside e x) ∧
    ∃ v : Fin (2 ^ k) → Word k, (∀ i j, v i = v j → i = j) ∧
      (∀ x : Word k, Extreme x ↔ ∃ i, v i = x) ∧
      ∀ (x : Word k) (b : Bool),
        Permanent oddRule x b ↔ (∃ i, v i = x) ∧ b = oddThrees x := by
  obtain ⟨v, inj, image, _⟩ := WatsonTagged.sharp k
  have fixed : ∀ i, ∃ b, Permanent oddRule (v i) b :=
    fun i => ⟨oddThrees (v i), permanentExtreme ((image _).mpr ⟨i, rfl⟩)⟩
  refine ⟨alternating k, fun _ _ h => safe h, v, inj, image, ?_⟩
  intro x b
  constructor
  · intro hx
    have mem := exhausted (alternating k) v inj fixed hx
    obtain ⟨e, he, _⟩ := shared x x
    exact ⟨mem, (hx e he).symm.trans (permanentExtreme ((image x).mpr mem) e he)⟩
  · rintro ⟨mem, rfl⟩
    exact permanentExtreme ((image x).mpr mem)

end WatsonBoxes
