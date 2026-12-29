import Strategy

/- A policy may depend on the entire move history. The opponent is unrestricted.
   Either the prescribed side has already won or every consistent play has
   another move. A common infinite play witnesses a draw. -/
namespace EC5.Game
variable {n : Nat}

structure Node (n : Nat) where
  state : State n
  first : Bool
  history : List (Move n)

def beginAt (n : Nat) : Node n := ⟨opening n,true,[]⟩

def advance (x : Node n) (a : Move n) : Node n :=
  ⟨step x.state a, !x.first, a::x.history⟩

abbrev Policy (n : Nat) := List (Move n) → State n → Option (Move n)

def permits (side : Bool) (p : Policy n) (x : Node n) (a : Move n) : Prop :=
  legal true x.state a ∧ (x.first = side → p x.history x.state = some a)

inductive Prefix (side : Bool) (p : Policy n) : Node n → Prop
  | start : Prefix side p (beginAt n)
  | more {x a} : Prefix side p x → permits side p x a → Prefix side p (advance x a)

def survives (side : Bool) (p : Policy n) : Prop :=
  ∀ x, Prefix side p x →
    (finished x.state.pos x.state.started ∧ x.first ≠ side) ∨ ∃ a, permits side p x a

def infinite (side : Bool) (p : Policy n) (f : Nat → Node n) : Prop :=
  f 0 = beginAt n ∧ ∀ k, ∃ a, permits side p (f k) a ∧ f (k+1) = advance (f k) a

def wins (n : Nat) (side : Bool) : Prop :=
  ∃ p : Policy n, survives side p ∧ ¬∃ f, infinite side p f

def draw (n : Nat) : Prop :=
  (¬wins n true ∧ ¬wins n false) ∧
  ∃ (p q : Policy n) (f : Nat → Node n), survives true p ∧ survives false q ∧
    infinite true p f ∧ infinite false q f

theorem infinite_prefix {p : Policy n} {b : Bool} {f} (h : infinite b p f) (k) :
    Prefix b p (f k) ∧ (f k).history.length = k := by
  induction k with
  | zero => rw [h.1]; exact ⟨.start,rfl⟩
  | succ k ih =>
    obtain ⟨a,l,e⟩ := h.2 k
    rw [e]
    exact ⟨.more ih.1 l,by simp [advance,ih.2]⟩

theorem common {p q : Policy n} (hp : survives true p) (hq : survives false q) :
    ∃ f, infinite true p f ∧ infinite false q f := by
  let Both := {x : Node n // Prefix true p x ∧ Prefix false q x}
  have next (x : Both) : ∃ y : Both, ∃ a, permits true p x.val a ∧
      permits false q x.val a ∧ y.val = advance x.val a := by
    have move : ∃ a, permits true p x.val a ∧ permits false q x.val a := by
      cases t : x.val.first
      · rcases hq _ x.property.2 with done|⟨a,l⟩
        · exact (done.2 t).elim
        exact ⟨a,⟨l.1,fun e => by simp [t] at e⟩,l⟩
      · rcases hp _ x.property.1 with done|⟨a,l⟩
        · exact (done.2 t).elim
        exact ⟨a,l,⟨l.1,fun e => by simp [t] at e⟩⟩
    obtain ⟨a,l,m⟩ := move
    exact ⟨⟨advance x.val a,.more x.property.1 l,.more x.property.2 m⟩,a,l,m,rfl⟩
  let path : Nat → Both := Nat.rec (motive:=fun _ => Both)
    ⟨beginAt n,.start,.start⟩ (fun _ x => Classical.choose (next x))
  refine ⟨fun k => (path k).val,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · intro k
    obtain ⟨a,l,_,e⟩ := Classical.choose_spec (next (path k))
    exact ⟨a,l,e⟩
  · intro k
    obtain ⟨a,_,m,e⟩ := Classical.choose_spec (next (path k))
    exact ⟨a,m,e⟩

/-- R is a strategy invariant indexed by elapsed plies and whose turn it is
    relative to the protected side. -/
def preserves (R : Nat → Bool → State n → Prop) : Prop :=
  (∀ k s, R k true s → ∃ a, legal true s a ∧ R (k+1) false (step s a)) ∧
  (∀ k s, R k false s → finished s.pos s.started ∨
    ((∃ a, legal true s a) ∧ ∀ a, legal true s a → R (k+1) true (step s a)))

theorem policy_of {R : Nat → Bool → State n → Prop} {side : Bool}
    (h : preserves R) (start : R 0 side (opening n)) :
    ∃ p : Policy n, survives side p ∧ ∀ x, Prefix side p x →
      R x.history.length (x.first == side) x.state := by
  classical
  let p : Policy n := fun hist s =>
    if g : R hist.length true s then some (Classical.choose (h.1 _ _ g)) else none
  have keep (x : Node n) (u : Prefix side p x) :
      R x.history.length (x.first == side) x.state := by
    induction u with
    | start => cases side <;> exact start
    | @more x a prev adm ih =>
      by_cases eq : x.first = side
      · rw [show (x.first == side) = true by simp [eq]] at ih
        have chosen := adm.2 eq
        simp only [p,dite_eq_left ih,Option.some.injEq] at chosen
        have k := (Classical.choose_spec (h.1 _ _ ih)).2
        rw [chosen] at k
        simpa [advance,eq] using k
      · rw [beq_eq_false_iff_ne.mpr eq] at ih
        rcases h.2 _ _ ih with done|⟨_,f⟩
        · exact (adm.1.1 done).elim
        have turn : ((!x.first) == side) = true := by
          cases e : x.first <;> cases side <;> simp [e] at eq ⊢
        simpa only [advance,List.length_cons,turn] using f a adm.1
  refine ⟨p,?_,keep⟩
  intro x u
  have k := keep _ u
  by_cases eq : x.first = side
  · rw [show (x.first == side) = true by simp [eq]] at k
    exact Or.inr ⟨_, (Classical.choose_spec (h.1 _ _ k)).1,
      fun _ => by simp only [p,dite_eq_left k]⟩
  · rw [beq_eq_false_iff_ne.mpr eq] at k
    rcases h.2 _ _ k with done|⟨⟨a,l⟩,_⟩
    · exact Or.inl ⟨done,eq⟩
    · exact Or.inr ⟨a,l,fun e => (eq e).elim⟩

theorem nonlosing {side : Bool} (h : Safe true side (opening n)) :
    ∃ p : Policy n, survives side p := by
  obtain ⟨R,g,m⟩ := h
  have keep : preserves (fun _ => R) := ⟨fun _ => g.1,fun _ => g.2⟩
  obtain ⟨p,k,_⟩ := policy_of (side:=side) keep m
  exact ⟨p,k⟩

theorem draw_of (h : Draw true (opening n)) : draw n := by
  obtain ⟨p,f⟩ := nonlosing h.1
  obtain ⟨q,s⟩ := nonlosing h.2
  obtain ⟨path,k,l⟩ := common f s
  refine ⟨⟨?_,?_⟩,p,q,path,f,s,k,l⟩
  · rintro ⟨p',u,z⟩
    obtain ⟨g,a,_⟩ := common u s
    exact z ⟨g,a⟩
  · rintro ⟨q',u,z⟩
    obtain ⟨g,_,a⟩ := common f u
    exact z ⟨g,a⟩

end EC5.Game
