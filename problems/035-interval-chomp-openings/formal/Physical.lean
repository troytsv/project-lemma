import General

/- An alternative specification. The board consists only of safe moves.
A losing position admits an answer with the same property after every play. -/
namespace Physical

def Sum (a c t : Nat) := ∃ L : List Nat, L.sum=t ∧ ∀ g ∈ L, a ≤ g ∧ g ≤ 2*a-c
def Board (a c t : Nat) := 0<t ∧ Sum a c t
def take (a c : Nat) (P : Nat → Prop) (x y : Nat) :=
  P y ∧ (y<x ∨ ¬Sum a c (y-x))

inductive Lost (a c : Nat) : (Nat → Prop) → Prop where
  | play {P : Nat → Prop} (reply : ∀ x, P x → Nat)
      (legal : ∀ x h, take a c P x (reply x h))
      (step : ∀ x h, Lost a c (take a c (take a c P x) (reply x h))) : Lost a c P

def start (a c x : Nat) := Board a c x ∧ Lost a c (take a c (Board a c) x)

open JournalSix
variable {a c x : Nat} {P : Nat → Prop}

theorem monoid (h : c<a) : S a c x ↔ Sum a c x := by
  constructor
  · intro d
    induction d with
    | empty => exact ⟨[],rfl,by simp⟩
    | @append n g _ lo hi ih =>
      obtain ⟨L,e,v⟩ := ih
      refine ⟨g::L,by rw [List.sum_cons,e,Nat.add_comm],?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with t|t
      · omega
      · exact v k t
  · rintro ⟨L,rfl,v⟩
    induction L with
    | nil => exact .empty
    | cons g L ih =>
      have g0 := v g (by simp)
      rw [List.sum_cons,Nat.add_comm]
      exact S.append (ih fun j hj => v j (by simp [hj])) g0.1 (by omega)

def positive (P : Nat → Prop) (x : Nat) := 0<x ∧ P x

theorem move (h : c<a) : positive (remaining a c P x) = take a c (positive P) x := by
  funext y
  apply propext
  unfold positive remaining take
  constructor
  · rintro ⟨u,j,k⟩
    refine ⟨⟨u,j⟩,?_⟩
    by_cases v : y<x
    · exact .inl v
    exact .inr fun t => k ⟨y-x,(monoid h).mpr t,by omega⟩
  · rintro ⟨⟨u,j⟩,v⟩
    refine ⟨u,j,?_⟩
    rintro ⟨n,hn,b⟩
    rcases v with g|g
    · omega
    exact g (by rw [show y-x=n by omega]; exact (monoid h).mp hn)

theorem loses (h : c<a) (z : P 0) : Wins a c .B P ↔ Lost a c (positive P) := by
  constructor
  · intro w
    have forward : ∀ i Q, Wins a c i Q →
        (match i with
         | .A => ∃ y, positive Q y ∧ Lost a c (take a c (positive Q) y)
         | .B => Lost a c (positive Q)) := by
      intro i Q t
      induction t with
      | choose y hy ny _ ih =>
        exact ⟨y,⟨by omega,hy⟩,by rw [← move h]; exact ih⟩
      | answer _ _ ih =>
        have k := fun u (m : positive _ u) => ih u m.2 (Nat.ne_of_gt m.1)
        refine Lost.play (fun u m => Classical.choose (k u m)) ?_ ?_
        · intro u m
          rw [← move h]
          exact (Classical.choose_spec (k u m)).1
        · intro u m
          rw [← move h]
          exact (Classical.choose_spec (k u m)).2
    exact forward _ _ w
  · intro w
    generalize he : positive P = B at w
    induction w generalizing P with
    | play reply f _ ih =>
      subst_vars
      apply Wins.answer z
      intro u hu nu
      have q : positive P u := ⟨by omega,hu⟩
      let v := reply u q
      have hv := f u q
      have j : positive (remaining a c P u) v := by rw [move h]; exact hv
      refine Wins.choose v j.2 (Nat.ne_of_gt j.1) ?_
      exact ih u q (P:=remaining a c (remaining a c P u) v)
        ⟨⟨z,by rintro ⟨_,_,_⟩; omega⟩,by rintro ⟨_,_,_⟩; have := j.1; omega⟩
        (by rw [move h,move h])

theorem equiv (h : c<a) : opening a c x ↔ start a c x := by
  have e : positive (S a c) = Board a c := by
    funext t
    exact propext (and_congr_right (fun _ => monoid h))
  unfold opening start
  by_cases hx : x=0
  · subst x; simp [Board]
  have z : remaining a c (S a c) x 0 := ⟨.empty,by rintro ⟨_,_,_⟩; omega⟩
  rw [loses h z,move h,e,monoid h]
  unfold Board
  exact ⟨fun t => ⟨⟨by omega,t.1⟩,t.2.2⟩,fun t => ⟨t.1.2,hx,t.2⟩⟩

end Physical

