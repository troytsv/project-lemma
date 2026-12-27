module

public import Proof.Capacity
public import Proof.Rigidity

@[expose] public section

namespace Thin
open Zebra

def tone {r n : ℕ} (x : Cell (3*r+1) n) : ℕ := (x.1.val+x.2.val+r)%2
def portion (r n a : ℕ) := 2*(((r+1)*n+(1-a))/2)

variable {r n m : ℕ} {f : Fin m → Cell (3*r+1) n}

theorem tone_flip {x y : Cell (3*r+1) n} (p : Leap r x y) : tone x+tone y=1 := by
  have := shade_flip x y p
  unfold shade at *
  unfold tone
  omega

theorem tone_index (p : IsPath (Leap r) f) (i j : Fin m) (s : i.val%2=j.val%2) :
    tone (f i) = tone (f j) := by
  let z : Fin m := ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have rule (t : ℕ) (h : t<m) :
      if t%2=0 then tone (f ⟨t,h⟩) = tone (f z) else tone (f ⟨t,h⟩) + tone (f z)=1 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have u : t<m := by omega
      have s' := tone_flip (p.2 ⟨t,u⟩ ⟨t+1,h⟩ rfl)
      specialize ih u
      split_ifs at ih ⊢ <;> omega
  have a : if i.val%2=0 then tone (f i)=tone (f z) else tone (f i)+tone (f z)=1 :=
    rule _ i.isLt
  have b : if j.val%2=0 then tone (f j)=tone (f z) else tone (f j)+tone (f z)=1 :=
    rule _ j.isLt
  split_ifs at a b <;> omega

theorem pattern_at (p : IsPath (Leap r) f)
    (start : ∀ i : Fin m, i.val=0 ∨ i.val+1=m → ¬Middle (f i))
    (k : Fin m) (unique : ∀ i : Fin m, (Middle (f i) ∧ Middle (f (turn i))) ↔ i=k) :
    k.val%2=1 ∧ ∀ i : Fin m, Middle (f i) ↔
      ((i.val≤k.val ∧ i.val%2=1) ∨ (k.val<i.val ∧ i.val%2=0)) := by
  have test (t : ℕ) (h : t<m) : Middle (f ⟨t,h⟩) ↔
      ((t≤k.val ∧ t%2=1) ∨ (k.val<t ∧ t%2=0)) := by
    induction t with
    | zero =>
      have d := start ⟨0,h⟩ (.inl rfl)
      simp [d]
    | succ t ih =>
      have l : t<m := by omega
      let i : Fin m := ⟨t,l⟩
      let j : Fin m := ⟨t+1,h⟩
      have cross := unique i
      have nxt : turn i = j := Fin.ext (turn_val i h)
      rw [nxt] at cross
      have hit : Middle (f i) ∨ Middle (f j) :=
        (band_hit _ _ (p.2 i j rfl)).imp (mem_band _).mp (mem_band _).mp
      have prev := ih l
      change Middle (f i) ↔ _ at prev
      change Middle (f j) ↔ _
      by_cases e : t=k.val
      · have d := cross.mpr (Fin.ext e)
        have := prev.mp d.1
        exact iff_of_true d.2 (by omega)
      have ne : i≠k := fun z => e (congrArg Fin.val z)
      have exactly : Middle (f j) ↔ ¬ Middle (f i) :=
        ⟨fun hj hi => ne (cross.mp ⟨hi,hj⟩),hit.resolve_left⟩
      rw [exactly,prev]
      omega
  have a := (test _ k.isLt).mp ((unique k).mpr rfl).1
  exact ⟨by omega,fun i => test _ i.isLt⟩

/-- At an optimal full length, the unique direct middle jump comes after
    the larger half if its first mark is in family zero, the smaller half
    otherwise. They are equal precisely when the middle area is even. -/
theorem split_lengths (hr : 3≤r) (hn : 0<n) (p : IsPath (Leap r) f)
    (tight : m=2*(r+1)*n) :
    ∃ k : Fin m, k.val+1<m ∧
      (∀ i : Fin m, (Middle (f i) ∧ Middle (f (turn i))) ↔ i=k) ∧
      (∀ i : Fin m, Middle (f i) ↔
        ((i.val≤k.val ∧ i.val%2=1) ∨ (k.val<i.val ∧ i.val%2=0))) ∧
      k.val+1 = portion r n (tone (f k)) ∧
      m-(k.val+1) = portion r n (tone (f (turn k))) := by
  obtain ⟨_,start,k,g,one⟩ := open_shape hr hn p tight
  obtain ⟨odd,pattern⟩ := pattern_at p start k one
  have next := turn_val k g
  let L := (k.val+1)/2
  let R := (m-(k.val+1))/2
  rw [Nat.mul_assoc] at tight
  let left (i : Fin L) : Fin m := ⟨2*i.val+1,by have := i.isLt; unfold L at *; omega⟩
  let right (i : Fin R) : Fin m := ⟨k.val+1+2*i.val,by have := i.isLt; unfold R at *; omega⟩
  have capL : L≤((r+1)*n+(1-tone (f k)))/2 := by
    apply color_capacity (by unfold tone; omega) (fun i => f (left i))
    · intro i j eq
      have d := congrArg Fin.val (p.1 eq)
      dsimp only [left] at d
      exact Fin.ext (by omega)
    · intro i
      exact (pattern _).mpr (.inl (by have := i.isLt; dsimp only [left]; unfold L at *; omega))
    intro i
    exact tone_index p _ _ (by dsimp only [left]; omega)
  have capR : R≤((r+1)*n+(1-tone (f (turn k))))/2 := by
    apply color_capacity (by unfold tone; omega) (fun i => f (right i))
    · intro i j eq
      have d := congrArg Fin.val (p.1 eq)
      dsimp only [right] at d
      exact Fin.ext (by omega)
    · intro i
      exact (pattern _).mpr (.inr (by dsimp only [right]; omega))
    intro i
    exact tone_index p _ _ (by dsimp only [right]; omega)
  have flip := tone_flip (p.2 k _ next)
  refine ⟨k,g,one,pattern,?_⟩
  unfold portion
  unfold L at capL
  unfold R at capR
  omega

end Thin
