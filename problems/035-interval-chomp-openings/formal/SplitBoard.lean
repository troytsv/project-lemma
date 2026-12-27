import SplitWin
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

open JournalSix

theorem short (h : c<a) (d : Nat) (b : d≤3*a-c) :
    Physical.Sum a c d ↔ d=0 ∨ (a≤d ∧ d+c≤2*a) ∨ 2*a≤d := by
  rw [← Physical.monoid h]
  constructor
  · intro s
    clear b
    induction s with
    | empty => exact .inl rfl
    | append _ _ _ ih => omega
  have one : ∀ z, a≤z → z+c≤2*a → S a c z :=
    fun z u v => Nat.zero_add z ▸ S.append S.empty u v
  rintro (e|⟨u,v⟩|u)
  · exact e.symm ▸ S.empty
  · exact one _ u v
  have t := S.append (one (d-a) (by omega) (by omega)) (g:=a) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at t

theorem agreement (s : Shape a c P) (p : P x) :
    Physical.take a c P x=cut a c P x := by
  funext z; apply propext
  refine and_congr_right fun q => ?_
  have := s.bound p
  have := s.bound q
  have := s.lt
  rw [short s.lt _ (by omega)]
  unfold D; omega

theorem shortBoard (s : Shape a c P) : Physical.Lost a c P ↔ test a c P := by
  constructor
  · intro w
    induction w with
    | @play P reply legal _ ih =>
      apply Classical.byContradiction
      intro n
      obtain ⟨x,p,t⟩ := reach s n
      have l := legal x p
      have f := ih x p
      rw [agreement s p] at l f
      rw [agreement (s.keep _) l] at f
      exact separate (s.keep x) l t (f ((s.keep x).keep _))
  · intro w
    induction d : count P (4*a) using Nat.strongRecOn generalizing P with
    | ind k ih =>
      have step (x) (p : P x) : ∃ y, Physical.take a c P x y ∧
          Physical.Lost a c (Physical.take a c (Physical.take a c P x) y) := by
        obtain ⟨y,q,t⟩ := reach (s.keep x) (separate s p w)
        rw [agreement s p]
        refine ⟨y,q,?_⟩
        rw [agreement (s.keep x) q]
        have := (s.bound p).2
        have lt : count (duo a c P x y) (4*a)<count P (4*a) :=
          size_down (fun _ t => t.1.1) p (fun q => q.1.2 (.inl rfl)) _ (by omega)
        exact ih _ (d ▸ lt) ((s.keep _).keep _) t rfl
      exact .play (fun x p => Classical.choose (step x p))
        (fun x p => (Classical.choose_spec (step x p)).1)
        (fun x p => (Classical.choose_spec (step x p)).2)

def Closed (a c : Nat) (P : Board) : Prop :=
  (∀ x, P x → Physical.Board a c x) ∧
  ∀ y, P y → ∀ x, Physical.Board a c x → x≤y → Physical.Sum a c (y-x) → P x

theorem physicalD (r : Region a c) : D a c x y ↔ x≤y ∧ Physical.Sum a c (y-x) := by
  rw [← Physical.monoid r.2.1,member r]
  unfold D; omega

theorem Shape.ofMissing (r : Region a c) (g : Closed a c P) (l : a≤x)
    (u : x≤2*a-c) (p : ¬P x) : Shape a c P := by
  obtain ⟨d,e,f⟩ := r
  have r : Region a c := ⟨d,e,f⟩
  have know (z) (q : P z) :
      ((a≤z ∧ z≤2*a-c) ∨ 2*a≤z) ∧ ¬D a c x z := by
    obtain ⟨nz,v⟩ := g.1 _ q
    rw [← Physical.monoid e,member r] at v
    refine ⟨by omega,fun h => p (g.2 _ q _ ⟨by omega,?_⟩ ((physicalD r).mp h).1
      ((physicalD r).mp h).2)⟩
    rw [← Physical.monoid e,member r]; omega
  refine ⟨d,e,?_,?_,?_,?_⟩
  · intro z q; have h := know z q; unfold D at h; omega
  · intro z q t i j k
    refine g.2 _ q _ ⟨by omega,?_⟩ ((physicalD r).mp k).1 ((physicalD r).mp k).2
    rw [← Physical.monoid e,member r]; omega
  · intro z q _ t i j
    have h := know z q; unfold D at h
    refine g.2 _ q _ ⟨by omega,?_⟩ (by omega) ?_ <;>
      rw [← Physical.monoid e,member r] <;> omega
  · intro y i j k v b h q
    have m := know y k
    have n := know v q
    unfold D at m n; omega

theorem missing (r : Region a c) (g : Closed a c P)
    (hole : ∃ x, a≤x ∧ x≤2*a-c ∧ ¬P x) :
    Physical.Lost a c P ↔ test a c P := by
  obtain ⟨_,l,u,p⟩ := hole
  exact shortBoard (Shape.ofMissing r g l u p)

end
end Gap
