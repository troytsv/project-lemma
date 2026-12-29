import HistoryGate

/- Exact fastest win for the second player when later switches forget the
   preceding board. Quantification is over all history-dependent policies. -/
namespace EC5.HistorySpec
open Game SwitchTest
variable {n d : Nat}

def Deadline (p : Policy n) (d : Nat) : Prop :=
  ∀ x : Node n, Prefix p x →
    x.history.length ≤ d ∧
    ((Contract.over x.state ∧ x.first = true) ∨
      (x.history.length < d ∧ ∃ a, permitted p x a))

def bySecond (n d : Nat) : Prop := ∃ p : Policy n, Deadline p d

/-- A time bound cannot be met by omitting a response or by playing forever. -/
theorem deadline_play (p : Policy n) (w : Deadline p d) :
    (∀ x : Node n, Prefix p x →
      (Contract.over x.state → x.first = true) ∧
      (¬ Contract.over x.state → ∃ a, permitted p x a) ∧
      (x.first = true → ∀ a, permitted p x a ↔ legal true x.state a)) ∧
    ¬ ∃ f : Nat → Node n, f 0 = beginAt n ∧
      ∀ k, ∃ a, permitted p (f k) a ∧ f (k+1) = next (f k) a := by
  constructor
  · intro x h
    refine ⟨?_,?_,fun first a => ?_⟩
    · intro done
      rcases (w x h).2 with win | ⟨_,a,m⟩
      · exact win.2
      · exact (m.1.1 done).elim
    · intro active
      exact ((w x h).2.resolve_left (fun win => active win.1)).2
    · rw [allowed]
      simp [permits,first]
  · rintro ⟨f,start,each⟩
    have all (k : Nat) : Prefix p (f k) ∧ (f k).history.length = k := by
      induction k with
      | zero => rw [start]; exact ⟨.first,rfl⟩
      | succ k ih =>
        obtain ⟨a,m,e⟩ := each k
        rw [e]
        exact ⟨.add ih.1 m,by simp [next,ih.2]⟩
    obtain ⟨u,len⟩ := all (d+1)
    have le := (w _ u).1
    omega

private theorem pick {k : Nat} {s : State n} (h : Coherent s)
    (ok : check k true s = true) :
    0 < k ∧ ∃ a, legal true s a ∧ check (k-1) false (switchStep s a) = true := by
  cases k with
  | zero => simp [check] at ok
  | succ k =>
    rw [check] at ok
    split at ok
    · contradiction
    simp only [ite_true, List.any_eq_true] at ok
    obtain ⟨a,m,t⟩ := ok
    exact ⟨by omega,a,(exact_moves h true a).mp m,t⟩

private theorem replies {k : Nat} {s : State n} (h : Coherent s)
    (ok : check k false s = true) (live : ¬ Contract.over s) :
    0 < k ∧ (∃ a, legal true s a) ∧
      ∀ a, legal true s a → check (k-1) true (switchStep s a) = true := by
  have nt : ¬ stop (view s) = true := fun eq => live ((stopping s).mp eq)
  cases k with
  | zero => exact (nt (by simpa [check] using ok)).elim
  | succ k =>
    rw [check, ite_eq_right nt] at ok
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true,
      Bool.not_eq_true', List.all_eq_true] at ok
    refine ⟨by omega,?_, fun a l => ok.2 a ((exact_moves h true a).mpr l)⟩
    cases e : actions true (view s) with
    | nil => simp [e] at ok
    | cons a as => exact ⟨a,(exact_moves h true a).mp (by rw [e]; exact List.mem_cons_self)⟩

/-- Extract a policy from the original bounded check, including its time bound. -/
theorem of_check (ok : check d false (opening n) = true) : bySecond n d := by
  classical
  let p : Policy n := fun hist s =>
    if h : Coherent s ∧ check (d-hist.length) true s = true then
      some (Classical.choose (pick h.1 h.2).2)
    else none
  have inv {x : Node n} (u : Prefix p x) : Coherent x.state ∧
      x.history.length ≤ d ∧ check (d-x.history.length) (!x.first) x.state = true := by
    induction u with
    | first => exact ⟨by simp [Coherent],Nat.zero_le _,ok⟩
    | @add x a _ m ih =>
      obtain ⟨h,le,q⟩ := ih
      have w := (allowed p x a).mp m
      have b : 0 < d-x.history.length ∧
          check (d-x.history.length-1) x.first (switchStep x.state a) = true := by
        cases t : x.first
        · rw [t] at q
          have e : Coherent x.state ∧ check (d-x.history.length) true x.state = true :=
            ⟨h,q⟩
          have sel := w.2 t
          simp only [p,dite_eq_left e,Option.some.injEq] at sel
          have z := Classical.choose_spec (pick e.1 e.2).2
          rw [sel] at z
          exact ⟨(pick h q).1,z.2⟩
        · rw [t] at q
          have r := replies h q w.1.1
          exact ⟨r.1,r.2.2 a w.1⟩
      rw [transfer]
      simp only [play, List.length_cons, Bool.not_not]
      refine ⟨coherent h a, by omega, ?_⟩
      rw [show d - (x.history.length+1) = d - x.history.length - 1 by omega]
      exact b.2
  refine ⟨p,?_⟩
  intro x u
  obtain ⟨h,le,q⟩ := inv u
  refine ⟨le,?_⟩
  cases t : x.first
  · rw [t] at q
    have e : Coherent x.state ∧ check (d-x.history.length) true x.state = true := ⟨h,q⟩
    have r := pick e.1 e.2
    refine Or.inr ⟨by have := r.1; omega,Classical.choose r.2,?_⟩
    apply (allowed _ _ _).mpr
    exact ⟨(Classical.choose_spec r.2).1,fun _ => by simp only [p,dite_eq_left e]⟩
  · rw [t] at q
    by_cases f : Contract.over x.state
    · exact Or.inl ⟨f,rfl⟩
    have r := replies h q f
    obtain ⟨a,l⟩ := r.2.1
    exact Or.inr ⟨by have := r.1; omega,a,(allowed _ _ _).mpr ⟨l,by simp [t]⟩⟩

/-- First can delay for k more moves to a live first-player turn.
    Every second-player reply must be covered. -/
inductive Delay : Nat → Bool → State n → Prop where
  | alive {s} : ¬ Contract.over s → Delay 0 true s
  | choose {k s a} : legal true s a → a.1.val < 4 →
      Delay k false (switchStep s a) → Delay (k+1) true s
  | reply {k s} : (∀ a, legal true s a → a.1.val < 4) →
      (∀ a, legal true s a → Delay k true (switchStep s a)) → Delay (k+1) false s

def testDelay : Nat → Bool → State n → Bool
  | 0,b,s => b && !stop (view s)
  | k+1,b,s =>
    let c := actions true (view s)
    let good := fun a : Move n => decide (a.1.val < 4) && testDelay k (!b) (switchStep s a)
    if b then c.any good else c.all good

theorem delay_sound {k b} {s : State n} (h : Coherent s)
    (ok : testDelay k b s = true) : Delay k b s := by
  induction k generalizing s b with
  | zero =>
    cases b
    · simp [testDelay] at ok
    · apply Delay.alive
      intro f
      simp [testDelay,(stopping s).mpr f] at ok
  | succ k ih =>
    cases b
    · simp only [testDelay,Bool.false_eq_true,ite_false,List.all_eq_true,
        Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .reply (fun a l => (ok a ((exact_moves h true a).mpr l)).1)
        (fun a l => ih (coherent h a) (ok a ((exact_moves h true a).mpr l)).2)
    · simp only [testDelay,ite_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨a,mem,q,u⟩ := ok
      exact .choose ((exact_moves h true a).mp mem) q (ih (coherent h a) u)

theorem Delay.transfer {hn : 5 < n} {s : State n} {t : State 5} {k b}
    (q : Delay k b t) (h : Match hn s t) : Delay k b s := by
  induction q generalizing s with
  | alive f => exact .alive (fun z => f (h.over.mp z))
  | @choose k t a l m _ ih =>
    exact .choose ((h.moves _).mpr ⟨a,l,rfl⟩) m (ih (h.next_four a m))
  | reply low _ ih =>
    apply Delay.reply
    · intro a l
      obtain ⟨c,r,rfl⟩ := (h.moves a).mp l
      exact low c r
    · intro a l
      obtain ⟨c,r,rfl⟩ := (h.moves a).mp l
      exact ih c r (h.next_four c (low c r))

theorem Delay.bound {p : Policy n} (w : Deadline p d)
    {x : Node n} (pr : Prefix p x) {k : Nat} (h : Delay k x.first x.state) :
    x.history.length + k + 2 ≤ d := by
  suffices aux : ∀ {b s}, Delay k b s → ∀ y : Node n, Prefix p y →
      y.first = b → y.state = s → y.history.length + k + 2 ≤ d from
    aux h x pr rfl rfl
  intro b s z
  clear h
  induction z with
  | alive live =>
    intro y u t e
    obtain ⟨_,a,l⟩ := (w y u).2.resolve_left (fun f => live (e ▸ f.1))
    have step := w _ (Prefix.add u l)
    have later := step.2.resolve_left (by simp [next,t])
    simp only [next,List.length_cons] at later
    omega
  | @choose k s a l _ _ ih =>
    intro y u t e
    have m : permitted p y a := (allowed _ _ _).mpr ⟨e.symm ▸ l,by simp [t]⟩
    have r := ih _ (Prefix.add u m) (by simp [next,t]) (by rw [HistorySpec.transfer]; simp [play,e])
    simp only [next,List.length_cons] at r
    omega
  | @reply k s _ _ ih =>
    intro y u t e
    obtain ⟨_,a,l⟩ := (w y u).2.resolve_left (by simp [t])
    have m : legal true s a := e ▸ ((allowed _ _ _).mp l).1
    have r := ih a m _ (Prefix.add u l) (by simp [next,t]) (by rw [HistorySpec.transfer]; simp [play,e])
    simp only [next,List.length_cons] at r
    omega

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem starts (hn : 2 ≤ n) :
    bySecond n (if n = 2 then 4 else 6) ∧
    Delay (if n = 2 then 2 else 4) true (opening n) := by
  by_cases h : 5 < n
  · have ne : n ≠ 2 := by omega
    simp only [ite_eq_right ne]
    obtain ⟨_,p,w⟩ := verified n (by omega)
    have z : Delay 4 true (opening 5) :=
      delay_sound (by simp [Coherent,opening]) (by decide +kernel)
    refine ⟨⟨p,fun x u => ⟨(w x u).1,(w x u).2.1⟩⟩,?_⟩
    exact z.transfer (hn:=h) ⟨by simp [Coherent,opening],by simp [Coherent,opening],
      fun _ _ _ _ => rfl,rfl,by simp [opening]⟩
  have e : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases e with rfl|rfl|rfl|rfl <;>
    exact ⟨of_check (by decide +kernel),
      delay_sound (by simp [Coherent,opening]) (by decide +kernel)⟩

theorem fastest (hn : 2 ≤ n) (d : Nat) :
    bySecond n d ↔ (if n = 2 then 4 else 6) ≤ d := by
  obtain ⟨⟨p,w⟩,h⟩ := starts hn
  constructor
  · rintro ⟨q,z⟩
    have b := h.bound z Prefix.first
    change 0 + (if n = 2 then 2 else 4) + 2 ≤ d at b
    split <;> split at b <;> omega
  · intro le
    refine ⟨p,?_⟩
    intro x u
    obtain ⟨a,b⟩ := w x u
    exact ⟨Nat.le_trans a le,b.imp_right (fun z => ⟨Nat.lt_of_lt_of_le z.1 le,z.2⟩)⟩

theorem single :
    (∃ a : Move 1, legal true (opening 1) a) ∧
    ∀ a : Move 1, legal true (opening 1) a →
      Contract.over (switchStep (opening 1) a) := by
  constructor
  · exact ⟨(0,1),(exact_moves (s:=opening 1) (by simp [Coherent,opening])
      true (0,1)).mp (by decide +kernel)⟩
  intro a _
  refine ⟨?_,a.2,?_⟩
  · simp [switchStep,opening,step]
  · intro i
    have e : i = a.1 := Subsingleton.elim _ _
    simp [switchStep,opening,step,put,e]

end EC5.HistorySpec
#print axioms EC5.HistorySpec.fastest
#print axioms EC5.HistorySpec.single
#print axioms EC5.HistorySpec.deadline_play
