module

public import Chomp026.Narrow
public import Chomp026.PhaseFacts

@[expose] public section

namespace Six.Domain

/-- Before column i, minimum letter at an earlier column ≥ l, with default 3. -/
def low (H : Nat → Nat) (k l : Nat) : Nat → Nat
  | 0 => 3
  | i+1 => if l ≤ i then min (low H k l i) (H i-k) else low H k l i

def tick (age h : Nat) : Nat :=
  if age = 0 then (if h = 3 then 1 else 0) else min 6 (age+1)

/-- Distance to the first 3, capped at six. Zero means there was no 3. -/
def age (H : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tick (age H k i) (H i-k)

variable {a i k l x : Nat} {H : Nat → Nat}

theorem low_le (hlt : x < i) (hxl : l ≤ x) : low H k l i ≤ H x-k := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [low, ite_eq_left (show l ≤ i by omega)]
    by_cases eq : x = i
    · subst x; exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))

theorem get_low (h : low H k l i < 3) :
    ∃ x, l ≤ x ∧ x < i ∧ H x-k = low H k l i := by
  induction i with
  | zero => simp [low] at h
  | succ i ih =>
    rw [low] at h ⊢
    by_cases hi : l ≤ i
    · rw [ite_eq_left hi] at h ⊢
      by_cases e : H i-k ≤ low H k l i
      · exact ⟨i,hi,by omega,(Nat.min_eq_right e).symm⟩
      · obtain ⟨y,hy,lt,eq⟩ := ih (by omega)
        exact ⟨y,hy,by omega,by omega⟩
    · rw [ite_eq_right hi] at h ⊢
      obtain ⟨y,hy,lt,eq⟩ := ih h
      exact ⟨y,hy,by omega,eq⟩

theorem get_age (h : 0 < age H k i) :
    ∃ x, x < i ∧ x + age H k i ≤ i ∧ H x-k = 3 := by
  induction i with
  | zero => simp [age] at h
  | succ i ih =>
    rw [age,tick] at h ⊢
    by_cases e : age H k i = 0
    · rw [ite_eq_left e] at h ⊢
      split at h
      · rename_i eq
        exact ⟨i,by omega,by rw [ite_eq_left eq]; omega,eq⟩
      · omega
    · rw [ite_eq_right e]
      obtain ⟨x,hx,le,eq⟩ := ih (by omega)
      exact ⟨x,by omega,by omega,eq⟩

def allowed (k j h z : Nat) : Bool :=
  decide (h ≤ digit z (j-35) + 1 ∧
          (h = 0 → digit z 6 ≠ 6 ∧ (k = 1 → j < 36)) ∧
          (k = 10 → j = 34 → digit z 0 = 0))

def nextMin (z j h l : Nat) : Nat :=
  if l ≤ j then min (digit z l) h else digit z l

def matchRow (z u d : Nat) (f : Nat → Nat) : Prop :=
  digit z 6 = u ∧ digit z 7 = d ∧ ∀ l, l < 6 → digit z l = f l

theorem allowed_good (ha : 39 ≤ a) (ho : a%2=1) (ok : Good a k H)
    (hi : i < a) {z d : Nat}
    (present : matchRow z (age H k i) d (fun l => low H k l i)) :
    allowed k (stage a i) (H i-k) z = true := by
  obtain ⟨u,_,m⟩ := present
  have b := ok.2.2.1 i hi
  have topo := stage_lt ha ho hi
  unfold allowed
  apply decide_eq_true
  refine ⟨?_,?_,?_⟩
  · rw [m _ (by omega)]
    dsimp only
    by_cases h : low H k (stage a i-35) i < 3
    · obtain ⟨x,xl,hx,e⟩ := get_low h
      have span : i+6 ≤ a+x := by
        unfold stage at xl
        (repeat' split at xl) <;> omega
      have := (ok.2.2.2.2.2 x i hx hi).1 span
      omega
    · omega
  · intro zero
    constructor
    · intro eq
      obtain ⟨x,hx,dist,e⟩ := get_age (H:=H) (k:=k) (i:=i) (by omega)
      have := (ok.2.2.2.2.2 x i hx hi).2 (by omega)
      omega
    · intro one
      have no := ok.2.2.2.1 i hi one
      have := stage_right ha ho hi (show 5 ≤ 7 by decide)
      omega
  · intro ten j
    obtain ⟨x,_,eq,early⟩ := ok.2.2.2.2.1
    have bound := early ten
    have := stage_right ha ho hi (show 7 ≤ 7 by decide)
    rw [m 0 (by decide)]
    dsimp only
    have := low_le (H:=H) (k:=k) (x:=x) (i:=i) (by omega) (Nat.zero_le x)
    omega

theorem next_good (ha : 39 ≤ a) (ho : a%2=1) (hi : i < a) {z d : Nat}
    (present : matchRow z (age H k i) d (fun l => low H k l i)) (hl : l < 6) :
    nextMin z (stage a i) (H i-k) l = low H k l (i+1) := by
  have := stage_wrap ha ho hi
  unfold nextMin
  rw [low, present.2.2 l hl]
  have iffL : l ≤ stage a i ↔ l ≤ i := by omega
  simp only [iffL]

end Six.Domain
