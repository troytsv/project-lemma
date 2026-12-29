import Std

/- Three pegs. Disk indices start at zero, hence disk 0 is the smallest.
   The only counterfactual is runs=false, which bars immediate reuse. -/
namespace EC5
abbrev Peg := Fin 3
abbrev Board (n : Nat) := Fin n → Peg
abbrev Move (n : Nat) := Fin n × Peg
variable {n : Nat}

structure State (n : Nat) where
  pos : Board n
  last : Option (Fin n)
  before : List (Board n)
  started : Bool

def opening (n : Nat) : State n := ⟨fun _ => 0, none, [], false⟩

def put (p : Board n) (a : Move n) : Board n :=
  fun i => if i = a.1 then a.2 else p i

def fits (p : Board n) (a : Move n) : Prop :=
  p a.1 ≠ a.2 ∧ ∀ i : Fin n, i < a.1 → p i ≠ p a.1 ∧ p i ≠ a.2

def priority (p : Board n) (a : Move n) : Prop :=
  ∃ i : Fin n, i.val = a.1.val+1 ∧ p i = a.2

def finished (p : Board n) (started : Bool) : Prop :=
  started = true ∧ ∃ x : Peg, ∀ i : Fin n, p i = x

def raw (runs : Bool) (s : State n) (a : Move n) : Prop :=
  fits s.pos a ∧ (s.last = some a.1 → runs = true ∧ put s.pos a ∉ s.before)

def legal (runs : Bool) (s : State n) (a : Move n) : Prop :=
  ¬finished s.pos s.started ∧ raw runs s a ∧
    (priority s.pos a ∨ ¬∃ b, raw runs s b ∧ priority s.pos b)

def step (s : State n) (a : Move n) : State n :=
  ⟨put s.pos a, some a.1, s.pos :: (if s.last = some a.1 then s.before else []),
   s.started || decide (a.1.val = 0)⟩

inductive Reach (runs : Bool) : State n → Prop
  | initial : Reach runs (opening n)
  | play {s a} : Reach runs s → legal runs s a → Reach runs (step s a)

/-- Only the running disk may differ on any board remembered in this run. -/
def Coherent (s : State n) : Prop :=
  ∀ d, s.last = some d → ∀ b ∈ s.before, ∀ i, i ≠ d → b i = s.pos i

theorem coherent_step {s : State n} (h : Coherent s) (a : Move n) :
    Coherent (step s a) := by
  intro d hd b hb i hi
  change some a.1 = some d at hd
  obtain rfl := Option.some.inj hd
  change b i = put s.pos a i
  rw [put, ite_eq_right hi]
  change b ∈ s.pos :: (if s.last = some a.1 then s.before else []) at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · split at hb
    · exact h _ ‹_› b hb i hi
    · contradiction

theorem Reach.coherent {runs} {s : State n} (r : Reach runs s) : Coherent s := by
  induction r with
  | initial => simp [Coherent, opening]
  | play _ _ ih => exact coherent_step ih _

theorem repeated {s : State n} (h : Coherent s) (a : Move n)
    (hl : s.last = some a.1) :
    put s.pos a ∈ s.before ↔ ∃ b ∈ s.before, b a.1 = a.2 := by
  constructor
  · intro m
    exact ⟨_, m, by simp [put]⟩
  · rintro ⟨b,m,e⟩
    have eq : put s.pos a = b := by
      funext i
      by_cases k : i = a.1
      · simpa [put,k] using e.symm
      · simpa [put,k] using (h _ hl b m i k).symm
    exact eq.symm ▸ m

structure View (n : Nat) where
  pos : Board n
  last : Option (Fin n)
  ban : Peg → Bool
  started : Bool

def view (s : State n) : View n :=
  ⟨s.pos, s.last, fun x => s.before.any (fun b => s.last.any (fun d => b d == x)), s.started⟩

def after (v : View n) (a : Move n) : View n :=
  ⟨put v.pos a, some a.1,
   fun x => (v.pos a.1 == x) || (v.last == some a.1 && v.ban x),
   v.started || decide (a.1.val = 0)⟩

theorem step_view (s : State n) (a : Move n) : view (step s a) = after (view s) a := by
  by_cases h : s.last = some a.1
  · simp [view,step,after,h]
  · simp [view,step,after,h,beq_eq_false_iff_ne.mpr h]

def base (runs : Bool) (v : View n) (a : Move n) : Bool :=
  decide (v.pos a.1 ≠ a.2 ∧ ∀ i : Fin n, i < a.1 → v.pos i ≠ v.pos a.1 ∧ v.pos i ≠ a.2)
    && (v.last != some a.1 || (runs && !v.ban a.2))

def urgent (v : View n) (a : Move n) : Bool :=
  decide (∃ i : Fin n, i.val = a.1.val+1 ∧ v.pos i = a.2)

def stop (v : View n) : Bool :=
  v.started && decide (∃ x : Peg, ∀ i : Fin n, v.pos i = x)

def actions (runs : Bool) (v : View n) : List (Move n) :=
  let candidates := ((List.finRange n).flatMap fun d =>
    (List.finRange 3).map fun t => (d,t)).filter (base runs v)
  if stop v then [] else candidates.filter (fun a => urgent v a || !candidates.any (urgent v))

theorem base_correct {s : State n} (h : Coherent s) (runs) (a : Move n) :
    base runs (view s) a = true ↔ raw runs s a := by
  unfold base
  rw [Bool.and_eq_true, decide_eq_true_iff]
  by_cases e : s.last = some a.1
  · simp [raw, e, repeated h a e, view, fits]
  · simp [raw,e,view,fits]

theorem exact_moves {s : State n} (h : Coherent s) (runs) (a : Move n) :
    a ∈ actions runs (view s) ↔ legal runs s a := by
  have hp (b : Move n) : urgent (view s) b = true ↔ priority s.pos b := by
    exact decide_eq_true_iff
  have ht : stop (view s) = true ↔ finished s.pos s.started := by
    unfold stop
    rw [Bool.and_eq_true, decide_eq_true_iff]
    rfl
  have all (b : Move n) : b ∈ ((List.finRange n).flatMap fun d =>
      (List.finRange 3).map fun t => (d,t)) := by
    exact List.mem_flatMap.mpr ⟨b.1,List.mem_finRange _,List.mem_map.mpr ⟨b.2,List.mem_finRange _,rfl⟩⟩
  unfold actions
  dsimp only
  split
  · rename_i e
    simp [legal, ht.mp e]
  · rename_i e
    have hn := mt ht.mpr e
    simp only [List.mem_filter, all, true_and, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, base_correct h, hp, legal, hn, not_false_eq_true]

end EC5
