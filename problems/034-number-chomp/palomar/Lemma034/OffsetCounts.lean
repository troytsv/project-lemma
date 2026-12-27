module

public import Lemma034.OffsetMap

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

def shift (n : Nat) (A : Pool) : Pool := fun x => ∃ p, A p ∧ x=n+p

theorem shift_test {n : Nat} : shift n A (n+i) ↔ A i :=
  ⟨fun ⟨_,v,r⟩ => (Nat.add_left_cancel r).symm ▸ v,fun z => ⟨i,z,rfl⟩⟩

theorem shift_count {n : Nat} (pad : n+k≤N) (eq : ∀ x, x<N → (U x ↔ shift n A x))
    (bound : ∀ p, A p → p<k) : num N U=num k A := by
  apply Nat.le_antisymm
  · apply Box.inject (fun i j => i=n+j)
    · intro i l v
      obtain ⟨j,t,b⟩ := (eq i l).mp v
      exact ⟨j,bound j t,t,b⟩
    intro j _ _ i _ _ h p _ _ t
    omega
  apply Box.inject (fun i j => j=n+i)
  · intro i l v
    exact ⟨n+i,by omega,(eq _ (by omega)).mpr ⟨i,v,rfl⟩,rfl⟩
  intro j _ _ i _ _ h p _ _ t
  omega

namespace Base
variable (w : Base S R m d h)
include w

theorem total : targetCount S m (endAt m d h)=num d (target R) := by
  unfold targetCount
  apply shift_count (n:=2*m) (by unfold endAt; omega)
  · exact fun _ _ => w.remainder
  exact fun _ => w.shortTarget

theorem count : num (endAt m d h) (Atom S)+num d (target R)=m := by
  have c := cells w.numerical w.numerical.basic w.rail.early (fun _ u =>
    w.tail _ (by unfold endAt at u; omega))
  have q := quota w.numerical (w.atom w.zero (by have := w.two; omega)) w.rail.limit
  simp only [Nat.add_zero] at q
  have r := partition S (apery S m) (endAt m d h)
  rw [← w.total]
  unfold targetCount
  omega

theorem triggered (u : Atom S x) (e : x≠m)
    (s : special S m S i) (v : above S x i) :
    trigger S m (endAt m d h) x := by
  obtain ⟨p,j,rfl⟩ := w.lower u.1
  obtain ⟨a,b,rfl⟩ := w.tops.mp s
  have y : m+p ≠ 2*m+a := fun eq => (s.1.2 (eq ▸ u))
  obtain ⟨q,t,rfl⟩ := (w.compare y).mp v
  exact w.cut.mpr ⟨p,⟨j,by omega,w.short _ _ j t b.2⟩,rfl⟩

theorem exposed : Exposed S m (endAt m d h) := by
  intro x u e v
  refine ⟨⟨u,(live_atom u w.numerical.basic e).1⟩,?_⟩
  intro i a b
  by_cases t : Atom S i
  · exact under t u.1 b
  exact False.elim (v (w.triggered u e ⟨⟨⟨a.1.1,a.2⟩,t⟩,a.1.2⟩ b))

theorem plenty (t : d≤p) (u : p<m) : Spare S (apery S m) (m+p) := by
  have := w.lt
  refine w.exposed _ (w.atom (w.full _ t) u) (by omega) ?_
  intro z
  obtain ⟨q,⟨_,_,q0⟩,q1⟩ := w.cut.mp z
  omega

end Base
end Chomp.Band
