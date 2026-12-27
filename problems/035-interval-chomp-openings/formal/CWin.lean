import CBoard
import EvenAnswers
namespace Current

open Interval

theorem resolve {a c b : Nat} {J F S : Mark} {P : Pos}
    (bounded : ∀ Q, S Q → ∀ x, Q x → x<b)
    (closed : ∀ Q, S Q → ∀ x, Q x → S (cut a c Q x))
    (recur : ∀ Q, S Q → (F Q ↔ ¬ (J Q ∨ ∃ x, Q x ∧ F (cut a c Q x))))
    (p : S P) : F P ↔ Loss a c J P := by
  induction u : count P b using Nat.strongRecOn generalizing P with
  | ind n ih =>
    rw [recur P p,not_or,recursion]
    refine and_congr_right fun _=> not_congr (exists_congr fun x=>and_congr_right fun h=>?_)
    have lt := dropSize a c h b (bounded _ p x h)
    exact ih _ (u ▸ lt) (closed _ p x h) rfl

end Current
