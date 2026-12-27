import Rule
import Physical

namespace Interval
open JournalSix
abbrev Mark := Board → Prop
def off : Mark := fun _ => False

/- An exposed board admits an immediate winning exit outside this reduced game.
   All board points, even a point labelled zero, are playable. -/
inductive Play (a c : Nat) (J : Mark) : Bool → Board → Prop where
  | exit {P} : J P → Play a c J true P
  | pick {P : Board} {x} : P x → Play a c J false (cut a c P x) → Play a c J true P
  | all {P} : ¬J P → (∀ x, P x → Play a c J true (cut a c P x)) → Play a c J false P

abbrev Loss (a c : Nat) (J : Mark) := Play a c J false
def goodAt (a c : Nat) (J : Mark) (P : Board) (x : Nat) :=
  P x ∧ Loss a c J (cut a c P x)
def bounded (P : Board) := ∃ n, ∀ x, P x → x<n

variable {a c x : Nat} {P Q : Board} {J : Mark} {t : Bool}

theorem out (w : Play a c J t P) : ¬Play a c J (!t) P := by
  induction w with
  | exit h =>
    intro g; cases g with
    | all j _ => exact j h
  | @pick P x h _ ih =>
    intro g; cases g with
    | all _ b => exact ih (b x h)
  | all h _ ih =>
    intro g; cases g with
    | exit k => exact h k
    | pick e v => exact ih _ e v

theorem cutBound (a c x : Nat) (P : Board) : bounded (cut a c P x) :=
  ⟨x+2*a,fun _ e => Nat.lt_of_not_ge (fun h => e.2 (.inr (.inr h)))⟩

theorem total (b : bounded P) : Play a c J true P ∨ Loss a c J P := by
  rcases b with ⟨n,b⟩
  induction s : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    by_cases j : J P
    · exact .inl (.exit j)
    by_cases e : ∃ x, goodAt a c J P x
    · obtain ⟨x,h,v⟩ := e
      exact .inl (.pick h v)
    right
    refine .all j ?_
    intro x h
    have dec : count (cut a c P x) n < count P n :=
      size_down (fun _ u => u.1) h (fun u => u.2 (.inl rfl)) n (b x h)
    exact (ih _ (s ▸ dec) (fun y f => b y f.1) rfl).resolve_right
      (fun u => e ⟨x,h,u⟩)

theorem recursion : Loss a c J P ↔ ¬J P ∧ ¬∃ x, goodAt a c J P x := by
  constructor
  · intro g
    cases g with
    | all j b =>
      refine ⟨j,?_⟩
      rintro ⟨x,h,v⟩
      exact out (b x h) v
  · rintro ⟨j,n⟩
    exact .all j fun x h => (total (cutBound a c x P)).resolve_right
      (fun v => n ⟨x,h,v⟩)

theorem represent (r : Region a c) (z : P 0) :
    Wins a c .B P ↔ Loss a c off (Physical.positive P) := by
  have move : ∀ Q x, Physical.positive (remaining a c Q x) =
      cut a c (Physical.positive Q) x := by
    intro Q x
    rw [del r]
    funext y; apply propext
    exact and_assoc.symm
  constructor
  · intro w
    have corr : ∀ i Q, Wins a c i Q → Play a c off
        (match i with | .A => true | .B => false) (Physical.positive Q) := by
      intro i Q g
      induction g with
      | choose x hx nz _ ih =>
        rw [move] at ih
        exact .pick ⟨by omega,hx⟩ ih
      | answer _ _ ih =>
        refine .all (fun t => t) ?_
        rintro x ⟨p,h⟩
        rw [← move]
        exact ih x h (by omega)
    exact corr _ _ w
  · have corr : ∀ t Q, Play a c off t Q → ∀ B : Board, B 0 → Physical.positive B = Q →
        Wins a c (if t then .A else .B) B := by
      intro t Q g
      induction g with
      | exit h => exact False.elim h
      | @pick P x hx _ ih =>
        intro B hz e
        subst P
        exact .choose x hx.2 (Nat.ne_of_gt hx.1) (ih _ ⟨hz,by
          rintro ⟨_,_,_⟩; have := hx.1; omega⟩ (move B x))
      | all _ _ ih =>
        intro B hz e
        subst_vars
        refine .answer hz fun x h n => ih x ⟨by omega,h⟩ _ ⟨hz,?_⟩ (move B x)
        rintro ⟨_,_,_⟩; omega
    intro w
    exact corr false _ w P z rfl

theorem physicalOpen (r : Region a c) :
    opening a c x ↔ goodAt a c off (Physical.Board a c) x := by
  have eq : Physical.Board a c = Physical.positive (S a c) := by
    funext y
    exact propext (and_congr_right (fun _ => (Physical.monoid r.2.1).symm))
  rw [eq]
  by_cases nx : x=0
  · subst x
    simp [goodAt,Physical.positive,opening]
  have z : remaining a c (S a c) x 0 := ⟨.empty,by rintro ⟨_,_,_⟩; omega⟩
  unfold opening goodAt
  rw [represent r z, del r]
  rw [show Physical.positive (cut a c (S a c) x) = cut a c (Physical.positive (S a c)) x by
    funext y; apply propext; exact and_assoc.symm]
  exact ⟨fun t => ⟨⟨by omega,t.1⟩,t.2.2⟩,fun t => ⟨t.1.2,nx,t.2⟩⟩

end Interval

