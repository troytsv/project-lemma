import Large
import Play

namespace EC5.Game
variable {n : Nat}

/-- The clock is an upper bound on the length of any play which follows
    the strategy extracted from this finite tree. -/
def clocked (limit k : Nat) (b : Bool) (s : State n) : Prop :=
  k ≤ limit ∧ Reach true s ∧ forceWithin true (limit-k) b (view s) = true

theorem timer (limit : Nat) : preserves (n:=n) (clocked limit) := by
  constructor
  · rintro k s ⟨le,r,o⟩
    cases e : limit-k with
    | zero => simp [e,forceWithin] at o
    | succ m =>
      rw [e,forceWithin] at o
      split at o
      · contradiction
      simp only [ite_true,List.any_eq_true] at o
      obtain ⟨a,h,z⟩ := o
      have l := (exact_moves r.coherent true _).mp h
      exact ⟨a,l,by omega,.play r l,by rwa [show limit-(k+1)=m by omega,step_view]⟩
  · rintro k s ⟨le,r,o⟩
    by_cases t : stop (view s) = true
    · exact Or.inl ((stopping s).mp t)
    right
    cases e : limit-k with
    | zero => simp [e,forceWithin,t] at o
    | succ m =>
      rw [e,forceWithin,ite_eq_right t] at o
      simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.not_eq_true',
        List.all_eq_true] at o
      constructor
      · cases h : actions true (view s) with
        | nil => simp [h] at o
        | cons a as =>
          exact ⟨a,(exact_moves r.coherent true _).mp (by rw [h]; exact List.mem_cons_self)⟩
      · intro a l
        refine ⟨by omega,.play r l,?_⟩
        rw [show limit-(k+1)=m by omega,step_view]
        exact o.2 a ((exact_moves r.coherent true _).mpr l)

theorem winning {b : Bool} {limit : Nat}
    (ok : forceWithin true limit b (view (opening n)) = true) : wins n b := by
  have base : clocked limit 0 b (opening n) := ⟨Nat.zero_le _,.initial,ok⟩
  obtain ⟨p,s,h⟩ := policy_of (timer limit) base
  refine ⟨p,s,?_⟩
  rintro ⟨f,g⟩
  obtain ⟨m,k⟩ := infinite_prefix g (limit+1)
  have bound := (h _ m).1
  omega

theorem exclusive {n : Nat} {side : Bool} (w : wins n side) : ¬wins n (!side) := by
  obtain ⟨p,u,h⟩ := w
  rintro ⟨q,v,_⟩
  cases side
  · obtain ⟨f,_,r⟩ := common v u
    exact h ⟨f,r⟩
  · obtain ⟨f,r,_⟩ := common u v
    exact h ⟨f,r⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem one : wins 1 true := by
  apply winning (limit:=1)
  decide +kernel

theorem two : wins 2 false := by
  apply winning (limit:=4)
  decide +kernel

theorem three : wins 3 false := by
  apply winning (limit:=10)
  decide +kernel

theorem four : wins 4 false := by
  apply winning (limit:=20)
  decide +kernel

theorem classification (n : Nat) (pos : 0 < n) :
    (wins n true ↔ n = 1) ∧ (wins n false ↔ 2 ≤ n ∧ n ≤ 4) ∧
    (draw n ↔ 5 ≤ n) := by
  have lose {m : Nat} {side : Bool} (w : wins m side) : ¬draw m := by
    intro d
    cases side
    · exact d.1.2 w
    · exact d.1.1 w
  have small (m : Nat) (h : 2 ≤ m ∧ m ≤ 4) : wins m false := by
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl
    · exact two
    · exact three
    · exact four
  by_cases h : n = 1
  · subst n
    exact ⟨⟨fun _ => rfl,fun _ => one⟩,⟨fun w => (exclusive one w).elim,by omega⟩,
      ⟨fun d => (lose one d).elim,by omega⟩⟩
  by_cases s : 2 ≤ n ∧ n ≤ 4
  · have w := small n s
    exact ⟨⟨fun u => (exclusive w u).elim,by omega⟩,⟨fun _ => s,fun _ => w⟩,
      ⟨fun d => (lose w d).elim,by omega⟩⟩
  · have d := draw_of (draw_large (show 5 ≤ n by omega))
    exact ⟨⟨fun u => (d.1.1 u).elim,by omega⟩,⟨fun w => (d.1.2 w).elim,by omega⟩,
      ⟨by omega,fun _ => d⟩⟩

end EC5.Game
