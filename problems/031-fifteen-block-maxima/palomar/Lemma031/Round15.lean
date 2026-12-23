module

public import Lemma031.Core15

@[expose] public section

namespace Stars15.Inverse

def target (k : ℕ) : ℕ :=
  max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24+1))

theorem target_step (k : ℕ) (hk : 27 ≤ k) : target (k+24) = target k + 81 := by
  have q : 5*(k+24)/24 = 5*k/24 + 5 := by omega
  have r : 9*(5*(k+24)/24)/5 = 9*(5*k/24)/5 + 9 := by rw [q]; omega
  unfold target
  rw [r,q]
  omega

theorem rank_to_target (k v : ℕ) (limit : v ≤ 4*k)
    (rank : 5*v ≤ 15*k+9*((4*k-v)/3)) : v ≤ target k := by
  unfold target
  omega

/- Parameterization shared by the physical constructions.
The first three parallel labels get one special group of d-3r ordinary
copies. The next three absorb r extra incidences each. -/
structure Counts where
  x : ℕ
  d : ℕ
  r : ℕ
  m : ℕ
  u : ℕ
  w : ℕ

def choice (k : ℕ) : Counts :=
  let x := (4*k-target k)/3
  let r := (4*k-target k)%3
  let d := k-3*x
  let m := 3*d+2*r-k
  let b := d-r-m
  ⟨x,d,r,m,b/2,b-b/2⟩

def Good (p : Counts) (k : ℕ) :=
  3*p.x+p.d = k ∧
  3*p.r ≤ p.d ∧
  p.m+p.u+p.w+p.r = p.d ∧
  p.u+p.w+2*p.d+3*p.r ≤ k ∧
  (p.d-3*p.r)+p.m+p.w+p.d ≤ k ∧
  (p.d-3*p.r)+p.m+p.u+p.d ≤ k ∧
  9*p.x+(p.d-3*p.r)+p.m+p.u+p.w+2*p.d+3*p.r = target k

def bump (p : Counts) : Counts := ⟨p.x+5,p.d+9,p.r,p.m+3,p.u+3,p.w+3⟩

theorem bump_ok {k : ℕ} (hk : 27 ≤ k) (p : Counts) (g : Good p k) :
    Good (bump p) (k+24) := by
  unfold Good at g ⊢
  rw [target_step k hk]
  dsimp [bump]
  omega

def Den (k : ℕ) := 27*k ≤ 8*target k+13 ∧ 3*k ≤ target k ∧ target k ≤ 4*k

set_option maxHeartbeats 1000000 in
private theorem ground : ∀ i : Fin 24, Good (choice (27+i.val)) (27+i.val) ∧ Den (27+i.val) := by
  unfold Good Den
  decide +kernel

theorem target_spec (k : ℕ) (hk : 27 ≤ k) : (∃ p, Good p k) ∧ Den k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < 51
    · obtain ⟨a,b⟩ := ground ⟨k-27, by omega⟩
      simp only [show 27 + (k-27) = k by omega] at a b
      exact ⟨⟨_,a⟩,b⟩
    have hprev : 27 ≤ k-24 := by omega
    obtain ⟨⟨p,g⟩,d⟩ := ih (k-24) (by omega) hprev
    have eq : k-24+24 = k := by omega
    have next := bump_ok hprev p g
    have step := target_step (k-24) hprev
    rw [eq] at next step
    refine ⟨⟨_,next⟩,?_⟩
    unfold Den at d ⊢
    omega

end Stars15.Inverse
