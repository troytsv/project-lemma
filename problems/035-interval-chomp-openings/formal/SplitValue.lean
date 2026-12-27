import TwoSteps
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

theorem reach (s : Split a c r P) (z : ¬rule a r P) : back a c r P := by
  by_cases e : low a r P%2=high a r P%2
  · by_cases m : low a r P%2=0
    · have ne : ¬even a r P := fun h => z (.inl h)
      unfold even at ne
      exact flat s.toField m (by omega) (by omega)
    exact twoOdd s (by omega) (by omega) fun h => z (.inr h)
  exact mixed s.toField e

theorem loss (s : Split a c r P) : Loss a c off P ↔ rule a r P := by
  induction d : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have aux (x) (p : P x) : Loss a c off (cut a c P x) ↔ rule a r (cut a c P x) := by
      have lt : count (cut a c P x) (2*a)<count P (2*a) :=
        size_down (fun _ w => w.1) p (fun v => v.2 (.inl rfl)) _ (s.bound _ p)
      exact ih _ (d ▸ lt) (s.stay x) rfl
    rw [recursion]
    constructor
    · rintro ⟨_,w⟩
      apply Classical.byContradiction; intro no
      obtain ⟨x,p,q⟩ := reach s no
      exact w ⟨x,p,(aux _ p).mpr q⟩
    · intro t
      refine ⟨fun h => h,?_⟩
      rintro ⟨x,p,q⟩
      exact separate s p t ((aux _ p).mp q)

def left (a : Nat) (P : Board) (x : Nat) := pop (T a P) 0 x
def right (a r : Nat) (P : Board) (x : Nat) := pop (T a P) (r+x) a
def pair (a r : Nat) (P : Board) (x : Nat) :=
  left a P x%2=1 ∧ right a r P x%2=1

theorem Field.after (s : Field a c r P) (l : x≤r) (u : x<a) :
    Split a c r (cut a c P x) := by
  refine ⟨s.stay _,?_⟩
  intro i d h j k v t
  have := (hitLow s.toRange u d).mp h
  have := (hitHigh s.toRange l u k v).mp t
  omega

theorem leftAfter (s : Range a c r) (l : x≤r) (u : x<a) :
    low a r (cut a c P x)=left a P x := by
  unfold low left
  rw [Gap.add _ (j:=x) (by omega) l,pop0 (l:=x) (r:=r) (by
    intro i b d h; have := (hitLow s u d).mp h; omega),Nat.add_zero]
  apply popEq; intro i _ d; rw [hitLow s u (by omega)]; exact and_iff_left d

theorem rightAfter (s : Range a c r) (l : x≤r) (u : x<a) :
    high a r (cut a c P x)=right a r P x := by
  unfold high right
  by_cases k : r+x≤a
  · rw [Gap.add _ (j:=r+x) (by omega) k,pop0 (l:=r) (r:=r+x) (by
      intro i b d h; have := (hitHigh s l u b (by omega)).mp h; omega),Nat.zero_add]
    apply popEq; intro j d f; rw [hitHigh s l u (by omega) f]; exact and_iff_left (by omega)
  · rw [pop0 (l:=r) (r:=a) (by
      intro i b d h; have := (hitHigh s l u b d).mp h; omega),pop0 (by intro z i j; omega)]

theorem testA (s : Field a c r P) (l : x≤r) (u : x<a) (p : P x) :
    Loss a c off (cut a c P x) ↔
      (bot a P%2=1 ∧ left a P x%2=0 ∧ right a r P x%2=0) ∨
      (pair a r P x ∧ ∃ b, first a r P b ∧ (bot a P+b+r)%2=0) := by
  have h := bd u p c
  rw [loss (s.after l u),rule,even,odd,leftAfter s.toRange l u,rightAfter s.toRange l u]
  constructor
  · rintro (e|⟨k,d,b,w,f⟩)
    · exact .inl (by omega)
    exact .inr ⟨⟨k,d⟩,b,⟨w.1,w.2.1.1,fun t j q => w.2.2 _ j
      ((hitLow s.toRange u (by have := w.1; omega)).mpr
        ⟨q,by have := (hitLow s.toRange u w.1).mp w.2.1; omega⟩)⟩,by omega⟩
  · rintro (e|⟨⟨k,d⟩,b,w,f⟩)
    · exact .inl (by omega)
    obtain ⟨i,_,hi,q⟩ := popPoint (P:=T a P) (l:=0) (r:=x) (by unfold left at k; omega)
    have := w.le q
    exact .inr ⟨k,d,b,⟨w.1,(hitLow s.toRange u w.1).mpr ⟨w.2.1,by omega⟩,
      fun t j q => w.2.2 _ j q.1⟩,by omega⟩

#print axioms loss
#print axioms testA
end
end Layers
