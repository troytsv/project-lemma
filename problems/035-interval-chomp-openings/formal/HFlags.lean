import HPathTest
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

/-- Two counters for a game in which some attacks on the lower counter
    are forbidden, and others may delete upper points freely. -/
structure Counters (a c : Nat) (guard keep : Mark) (L U : Board → Nat) : Prop where
  live : ∀ P, keep P → ¬guard P
  move : ∀ P, keep P → ∀ x, goodAt a c guard P x →
    keep (cut a c P x) ∧ (L (cut a c P x)%2≠L P%2 ∨ U (cut a c P x)%2≠U P%2)
  reply : ∀ P, keep P → L P%2=1 ∨ U P%2=1 →
    ∃ x, P x ∧ keep (cut a c P x) ∧ L (cut a c P x)%2=0 ∧ U (cut a c P x)%2=0

theorem Counters.loss {guard keep : Mark} {L U : Board → Nat}
    (v : Counters a c guard keep L U) (f : keep P) (h : bounded P) :
    Loss a c guard P ↔ L P%2=0 ∧ U P%2=0 := by
  obtain ⟨k,sz⟩ := h
  induction e : count P k using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) (g : keep (cut a c P x)) : Loss a c guard (cut a c P x) ↔
        L (cut a c P x)%2=0 ∧ U (cut a c P x)%2=0 :=
      ih _ (e ▸ dropSize a c p k (sz x p)) g (fun y z=>sz _ z.1) rfl
    rw [recursion,and_iff_right (v.live P f)]
    constructor
    · intro w
      apply Classical.byContradiction; intro j
      obtain ⟨x,p,g,l,u⟩ := v.reply P f (by omega)
      exact w ⟨x,p,(step x p g).mpr ⟨l,u⟩⟩
    rintro w ⟨x,p,z⟩
    have t := v.move P f x ⟨p,z⟩
    have := (step x p t.1).mp z; have := t.2; omega

structure Crown (a c d m : Nat) (P : Board) : Prop where
  row : Front a c (line a d m) 0 P
  full : ∀ i, i<m → P i
  pin : P (a-1)
  band : ∀ j, 1≤j → j≤m → P (a+j)

def ring (d m : Nat) (x : Nat) := 2*m≤x ∧ x<d+2
def Rn (d m : Nat) (P : Board) := pop P (2*m) (d+2)
def tips (a m : Nat) (P : Board) := pop P (2*a-m) (2*a+m)
def spanT (a m i : Nat) (P : Board) := pop P (2*a-m+i) (2*a+i)

theorem bitPop (P : Board) (i) : pop P i (i+1)=bit P i := by
  rw [pop,pop0 (by intro; omega),ite_eq_left (Nat.le_refl _),Nat.zero_add]

theorem crownX (f : Crown a c d m P) (h : t≤m) : Xn P t=t := by
  unfold Xn; rw [popfull (fun j _ l=>f.full j (by omega)),Nat.sub_zero]

theorem crownW (f : Crown a c d m P) :
    Wn a P 1 (m+1)=m := by
  unfold Wn; rw [popfull (by
    intro y l h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤y by omega)
    exact f.band j (by omega) (by omega))]; omega

theorem Crown.quiet (g : FieldG a c r d m s) (f : Crown a c d m P) : ¬clue a m P := by
  have := g.par; have := g.step
  have w : J a P=1 := bit1 f.pin
  rintro ⟨t,⟨l,u,_,v⟩|⟨_,_,v⟩|⟨_,b,_⟩⟩
  · rw [crownX f (by omega)] at v; omega
  · rw [crownX f (by omega)] at v; omega
  rw [crownW f] at b; omega

end
end EvenH
