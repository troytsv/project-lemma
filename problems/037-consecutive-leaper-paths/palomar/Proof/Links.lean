module

public import Proof.Routing

@[expose] public section

namespace Thin.Wide
variable {R : Lines} {P : Int → Prop} {r l t a p : Int}

/-- Constant along an integer interval. -/
theorem interval {F : Int → Prop} {s u : Int} (lo : s≤u)
    (e : ∀ i, s≤i → i<u → (F i ↔ F (i+1))) : F s ↔ F u := by
  suffices ∀ m : Nat, u=s+m → (F s ↔ F u) by
    exact this (u-s).toNat (by omega)
  intro m
  induction m generalizing u with
  | zero =>
    intro h
    rw [show u=s by omega]
  | succ m ih =>
    intro h
    have d := ih (u:=u-1) (by omega) (fun i b c => e i b (by omega)) (by omega)
    have f := e (u-1) (by omega) (by omega)
    rw [show u-1+1=u by omega] at f
    exact d.trans f

def E (P : Int → Prop) (i : Int) := P (2*i)
def O (P : Int → Prop) (i : Int) := P (2*i+1)

/-- On the second half of the core the pairing decreases the index by one.
    Index zero wraps to r. -/
theorem Balanced.shift (B : Balanced r P) (i : Int) (u : 1≤i) (v : i≤r) :
    (P (2*i+2*r+2) ↔ E P (i-1)) ∧ (P (2*i+2*r+3) ↔ O P (i-1)) := by
  have e := (B.1.1 (i-1) (by omega) (by omega)).symm
  have f := (B.2.1 (i-1) (by omega) (by omega)).symm
  unfold bank at e f
  rw [show 2*(i-1+r+2)+0=2*i+2*r+2 by omega, Int.add_zero] at e
  rw [show 2*(i-1+r+2)+1=2*i+2*r+3 by omega] at f
  exact ⟨e,f⟩

theorem Balanced.first (B : Balanced r P) :
    (P (2*r+2) ↔ E P r) ∧ (P (2*r+3) ↔ O P r) := by
  have e := B.1.2.symm
  have f := B.2.2.symm
  unfold bank at e f
  rw [show 2*(r+1)+0=2*r+2 by omega, Int.add_zero] at e
  rw [show 2*(r+1)+1=2*r+3 by omega] at f
  exact ⟨e,f⟩

theorem Balanced.recover (B : Balanced r P) (hr : 3≤r)
    (A : ∀ i, 0≤i → i≤r → (E P i ↔ P 0) ∧ (O P i ↔ P 0))
    (x : Int) (h : core r x) : P x ↔ P 0 := by
  unfold core at h
  by_cases k : x<2*r+2
  · have g := A (x/2) (by omega) (by omega)
    rcases (show x=2*(x/2) ∨ x=2*(x/2)+1 by omega) with e|e
    · exact (Iff.of_eq (congrArg P e)).trans g.1
    exact (Iff.of_eq (congrArg P e)).trans g.2
  by_cases y : x<2*r+4
  · rcases (show x=2*r+2 ∨ x=2*r+3 by omega) with rfl|rfl
    · exact B.first.1.trans (A r (by omega) (by omega)).1
    exact B.first.2.trans (A r (by omega) (by omega)).2
  let i := x/2-r-1
  have z : 1≤i ∧ i≤r := by dsimp only [i]; omega
  have g := B.shift i z.1 z.2
  have b := A (i-1) (by omega) (by omega)
  rcases (show x=2*i+2*r+2 ∨ x=2*i+2*r+3 by dsimp only [i]; omega) with e|e
  · exact (Iff.of_eq (congrArg P e)).trans (g.1.trans b.1)
  exact (Iff.of_eq (congrArg P e)).trans (g.2.trans b.2)

/-- The chain starts at the even core slot with index a. Its end
    is the odd core slot with index r. -/
structure Left (r l a : Int) (R : Lines) : Prop where
  len : 0<l
  first : R (2*a) (r-l) (-l)
  more : ∀ x, -l≤x → x< -1 → R x (x+r+1) (x+1)
  last : R (-1) r (2*r+1)

theorem Left.joint (H : Left r l a R) (g : Slots r l t R (fun x => ¬core r x))
    (x : Int) (lo : -l≤x) (hi : x<0) : Joint R x := by
  apply g.joint
  · by_cases e : x= -1
    · subst x; exact ⟨_,_,H.last⟩
    exact ⟨_,_,H.more x lo (by omega)⟩
  by_cases e : x= -l
  · subst x; exact ⟨_,_,H.first⟩
  have w := H.more (x-1) (by omega) (by omega)
  rw [show x-1+1=x by omega] at w
  exact ⟨_,_,w⟩

theorem Left.cover (H : Left r l a R) (e : Along R P)
    (x : Int) (lo : -l≤x) (hi : x<0) : P x ↔ O P r :=
  (interval (F:=P) (u:=-1) (s:=x) (by omega)
   (fun i u v => e (H.more i (by omega) v))).trans (e H.last)

theorem Left.turn (H : Left r l a R) (e : Along R P) : E P a ↔ O P r :=
  (e H.first).trans (H.cover e _ (by omega) (by have := H.len; omega))

end Thin.Wide
