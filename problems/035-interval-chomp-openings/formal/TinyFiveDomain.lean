import TinyFiveNarrow
import TinyFivePhase
set_option maxHeartbeats 600000

namespace Interval.Rotor.Domain

/-- Before column i, minimum letter at an earlier column ≥ l, with default 3. -/
def low (H : Nat → Nat) (k l : Nat) : Nat → Nat
  | 0 => 3
  | i+1 => if l ≤ i then min (low H k l i) (H i-k) else low H k l i

def tick (F : Form) (age h : Nat) : Nat :=
  if age = 0 then (if h = 3 then 1 else 0) else min F.c (age+1)

/-- Distance to the first 3, capped at six. Zero means there was no 3. -/
def age (F : Form) (H : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tick F (age F H k i) (H i-k)

variable {F: Form} {a i k l x : Nat} {H : Nat → Nat}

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

theorem get_age (h : 0 < age F H k i) :
    ∃ x, x < i ∧ x + age F H k i ≤ i ∧ H x-k = 3 := by
  induction i with
  | zero => simp [age] at h
  | succ i ih =>
    rw [age,tick] at h ⊢
    by_cases e : age F H k i = 0
    · rw [ite_eq_left e] at h ⊢
      split at h
      · rename_i eq
        exact ⟨i,by omega,by rw [ite_eq_left eq]; omega,eq⟩
      · omega
    · rw [ite_eq_right e]
      obtain ⟨x,hx,le,eq⟩ := ih (by omega)
      exact ⟨x,by omega,by omega,eq⟩

def allowed (F : Form) (k j h z : Nat) : Bool :=
  decide (h ≤ digit z (j+F.c-span F) + 1 ∧
          (h = 0 → digit z F.c ≠ F.c ∧ (k = 1 → j+F.c ≤ span F)) ∧
          (k = F.last → j+F.delay = span F+1 → digit z 0 = 0))

def nextMin (z j h l : Nat) : Nat :=
  if l ≤ j then min (digit z l) h else digit z l

def matchRow (F : Form) (z u d : Nat) (f : Nat → Nat) : Prop :=
  digit z F.c = u ∧ digit z (F.c+1) = d ∧ ∀ l, l < F.c → digit z l = f l

theorem allowed_good (ha : Fits F a) (ok : Good F a k H)
    (hi : i < a) {z d : Nat}
    (present : matchRow F z (age F H k i) d (fun l => low H k l i)) :
    allowed F k (stage F a i) (H i-k) z = true := by
  have := F.left
  have := F.right
  have := F.lower
  have := F.delayBound
  have := F.delayPos
  obtain ⟨u,_,m⟩ := present
  have b := ok.2.2.1 i hi
  have topo := stage_lt ha hi
  unfold allowed
  apply decide_eq_true
  refine ⟨?_,?_,?_⟩
  · rw [m _ (by omega)]
    dsimp only
    by_cases h : low H k (stage F a i+F.c-span F) i < 3
    · obtain ⟨x,xl,hx,e⟩ := get_low h
      have span : i+F.c ≤ a+x := by
        unfold Fits at ha
        unfold stage span at xl
        (repeat' split at xl) <;> omega
      have := (ok.2.2.2.2.2 x i hx hi).1 span
      omega
    · omega
  · intro zero
    constructor
    · intro eq
      obtain ⟨x,hx,dist,e⟩ := get_age (F:=F) (H:=H) (k:=k) (i:=i) (by omega)
      have := (ok.2.2.2.2.2 x i hx hi).2 (by omega)
      omega
    · intro one
      have no := ok.2.2.2.1 i hi one
      have := stage_right ha hi (w:=F.c-1) (by omega)
      omega
  · intro ten j
    obtain ⟨x,_,eq,early⟩ := ok.2.2.2.2.1
    have bound := early ten
    have := stage_right ha hi F.delayBound
    have := stage_right ha hi (w:=F.delay-1) (by omega)
    rw [m 0 (by omega)]
    dsimp only
    have := low_le (H:=H) (k:=k) (x:=x) (i:=i) (by omega) (Nat.zero_le x)
    omega

theorem next_good (ha : Fits F a) (hi : i < a) {z d : Nat}
    (present : matchRow F z (age F H k i) d (fun l => low H k l i)) (hl : l < F.c) :
    nextMin z (stage F a i) (H i-k) l = low H k l (i+1) := by
  have := stage_wrap ha hi
  unfold nextMin
  rw [low, present.2.2 l hl]
  have iffL : l ≤ stage F a i ↔ l ≤ i := by omega
  simp only [iffL]

end Interval.Rotor.Domain


