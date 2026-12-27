module

public import Lemma038.AbelianRows

@[expose] public section

/-! In a dense family, every row has exactly one private label. -/
namespace AbelianTriple.Rows
open Finset

variable {G : Type*} [AddCommGroup G] {S T : Finset G} {x a b c : G}

lemma Frame.unequal (t : Frame T a b c) (f : Free T) : a-b ≠ b-c := by
  intro e
  apply t.ab
  apply (f _ t.ha _ t.hb _ t.hc ?_).1
  calc
    a+c = (a-b)+(b+c) := by abel
    _ = b+b := by rw [e]; abel

/-- For the first arm of a cycle, at least one of the other two arms
supplies a negative double. -/
lemma forced (ap : Free S) (f : Free T) (d : Dense S T) (t : Frame T a b c)
    (hx : x ∈ S) (hu : x+(a-b) ∈ S) (hv : x+(b-c) ∈ S) (hw : x+(c-a) ∈ S) :
    x-(b-c)-(b-c) ∈ S ∨ x-(c-a)-(c-a) ∈ S := by
  have uv := t.unequal f
  have wu := t.rot.rot.unequal f
  rcases other d t.rot hu with h|h|h|h
  · exact (forbidden ap hv hx (step_ne x t.bc) h (by abel)).elim
  · left
    rcases other d t.rot h with k|k|k|k
    · rwa [show x+(a-b)+(c-b)+(c-a) = x-(b-c)-(b-c) by abel] at k
    · exact (forbidden ap hu h (step_ne _ t.bc.symm).symm k (by abel)).elim
    · exact (forbidden ap hv hu (fun e => uv (add_left_cancel e).symm) k (by abel)).elim
    · exact (forbidden ap hx hu (step_ne x t.ab).symm k (by abel)).elim
  · exact (forbidden ap hx hu (step_ne x t.ab).symm h (by abel)).elim
  · right
    rcases other d t.rot.rot h with k|k|k|k
    · exact (forbidden ap hw hu (fun e => wu (add_left_cancel e)) k (by abel)).elim
    · exact (forbidden ap hu h (step_ne _ t.ac).symm k (by abel)).elim
    · rwa [show x+(a-b)+(a-c)+(b-c) = x-(c-a)-(c-a) by abel] at k
    · exact (forbidden ap hw hx (step_ne x t.ac.symm) k (by abel)).elim

/-- The midpoint is the first arm. If it equals one of the endpoints
then the two other displacements agree. No cancellation of 2 is used. -/
lemma no_both (ap : Free S) (f : Free T) (t : Frame T a b c)
    (hu : x+(a-b) ∈ S) (v : x-(b-c)-(b-c) ∈ S) (w : x-(c-a)-(c-a) ∈ S) : False := by
  refine forbidden ap v hu ?_ w (by abel)
  intro h
  apply t.rot.unequal f
  calc
    b-c = x-(b-c) - (x-(b-c)-(b-c)) := by abel
    _ = c-a := by rw [h]; abel

lemma no_cycle (ap : Free S) (f : Free T) (d : Dense S T) (t : Frame T a b c)
    (hx : x ∈ S) (hu : x+(a-b) ∈ S) (hv : x+(b-c) ∈ S) (hw : x+(c-a) ∈ S) : False := by
  rcases forced ap f d t hx hu hv hw with v|w
  · rcases forced ap f d t.rot hx hv hw hu with w|u
    · exact no_both ap f t hu v w
    · exact no_both ap f t.rot.rot hw u v
  · rcases forced ap f d t.rot.rot hx hw hu hv with u|v
    · exact no_both ap f t.rot hv w u
    · exact no_both ap f t hu v w

lemma no_star (ap : Free S) (f : Free T) (d : Dense S T)
    (t : Frame T a b c) (hx : x ∈ S) (hu : x+(a-b) ∈ S)
    (s : ∀ i ∈ T, Shared S T x i) : False := by
  rcases arrows t.rot (s _ t.hb) with hv|h
  · rcases arrows t.rot.rot (s _ t.hc) with hw|k
    · exact no_cycle ap f d t hx hu hv hw
    · exact forbidden ap hv hx (step_ne x t.bc) k (by abel)
  · exact forbidden ap hu hx (step_ne x t.ab) h (by abel)

theorem private_entry (ap : Free S) (f : Free T) (n : T.card=3)
    (d : Dense S T) (hx : x ∈ S) : ∃ i ∈ T, ¬ Shared S T x i := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp n
  have t := frame n (a := a) (b := b) (c := c) (by simp [eq]) (by simp [eq])
    (by simp [eq]) ab ac bc
  rcases arrows t (h _ t.ha) with hu|hw
  · exact no_star ap f d t hx hu h
  · exact no_star ap f d t.swap hx hw h

lemma private_unique (n : T.card=3) (d : Dense S T) (hx : x ∈ S)
    (ha : a ∈ T) (hb : b ∈ T) (ua : ¬ Shared S T x a) (ub : ¬ Shared S T x b) : a=b := by
  by_contra ab
  obtain ⟨c,hc,ca,sc⟩ := d x hx a
  have cb : c ≠ b := by rintro rfl; contradiction
  have t := frame n ha hb hc ab ca.symm cb.symm
  obtain ⟨i,hi,ic,si⟩ := d x hx c
  rcases t.cases i hi with rfl|rfl|rfl <;> contradiction

end AbelianTriple.Rows
