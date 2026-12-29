import Pilot

namespace EC5

/-- In this region the protected player can play forever or win.
    On their turn one safe response suffices. Opposing turns are universal. -/
def Closed {n : Nat} (R : Bool → View n → Prop) : Prop :=
  (∀ v, R true v → ∃ a ∈ actions true v, R false (after v a)) ∧
  (∀ v, R false v → stop v = true ∨
      ((∃ a, a ∈ actions true v) ∧ ∀ a ∈ actions true v, R true (after v a)))

structure Record where
  onTurn : Bool
  state : View 5
  next : List Nat

structure Table where
  size : Nat
  get : Nat → Record

namespace Table

def has (tab : Table) (b : Bool) (v : View 5) (i : Nat) : Bool :=
  decide (i < tab.size) && (tab.get i).onTurn == b && same (tab.get i).state v

def region (tab : Table) (b : Bool) (v : View 5) : Prop :=
  ∃ i, tab.has b v i = true

def test (tab : Table) (i : Nat) : Bool :=
  let r := tab.get i
  let acts := actions true r.state
  if r.onTurn then
    acts.any (fun a => r.next.any (tab.has false (after r.state a)))
  else
    stop r.state || (!acts.isEmpty &&
      acts.all (fun a => r.next.any (tab.has true (after r.state a))))

def span (tab : Table) (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun k => tab.test (lo+k)

theorem from_span {tab : Table} {lo hi : Nat} (ok : tab.span lo hi = true)
    (i : Nat) (h : lo ≤ i) (u : i < hi) : tab.test i = true := by
  have t := List.all_eq_true.mp ok (i-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo + (i-lo) = i by omega] using t

theorem recover {tab : Table} {b : Bool} {v : View 5} (r : tab.region b v) :
    ∃ i, i < tab.size ∧ (tab.get i).onTurn = b ∧ (tab.get i).state = v := by
  obtain ⟨i,h⟩ := r
  simp only [has,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq,same_iff] at h
  exact ⟨i,h.1.1,h.1.2,h.2⟩

theorem closed {tab : Table} (all : ∀ i, i < tab.size → tab.test i = true) :
    Closed tab.region := by
  constructor
  · intro v r
    obtain ⟨i,lt,e,h⟩ := recover r
    have ok := all i lt
    simp only [test,e,ite_true,h,List.any_eq_true] at ok
    obtain ⟨a,m,j,_,hj⟩ := ok
    exact ⟨a,m,j,hj⟩
  · intro v r
    obtain ⟨i,lt,e,h⟩ := recover r
    have ok := all i lt
    simp only [test,e,Bool.false_eq_true,ite_false,h,Bool.or_eq_true,
      Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.any_eq_true] at ok
    rcases ok with ht|⟨m,k⟩
    · exact Or.inl ht
    right
    constructor
    · cases u : actions true v with
      | nil => simp [u] at m
      | cons a as => exact ⟨a,List.mem_cons_self⟩
    · intro a q
      obtain ⟨j,_,g⟩ := k a q
      exact ⟨j,g⟩

end Table
end EC5
