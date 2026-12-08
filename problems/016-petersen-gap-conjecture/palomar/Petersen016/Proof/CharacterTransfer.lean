module

public import Petersen016.Proof.Physical

@[expose] public section

namespace PetersenGap.Character

private theorem val_ne {a b : Fin 3} (h : a ≠ b) : a.val ≠ b.val :=
  fun e => h (Fin.ext e)

/-- A proper coloring at jumps 1, k and 3k gives a gap labelling with zero outer labels. -/
theorem outer_transfer {n k : ℕ} (hk : 0 < k) (hn : 2*k < n)
    (c : ℕ → Fin 3) (per : ∀ i, c (i%n) = c i)
    (h1 : ∀ i, c i ≠ c (i+1)) (hstep : ∀ i, c i ≠ c (i+k))
    (h3 : ∀ i, c i ≠ c (i+3*k)) :
    ∃ l : Vertex n → Fin 3, Admissible (petersen n k) (fun v => (l v).val) ∧
      ∀ z : ZMod n, l (z,false) = 0 := by
  let w (i : ℕ) : Col := (0,c i)
  have hw : GoodWord n k w := by
    intro j
    let i := j.val
    change goodAt k (fun t => w ((i+t)%n))
    have h1' := val_ne (h1 (i+k))
    have h0k := val_ne (hstep i)
    have hk2k := val_ne (hstep (i+k))
    have h2k3k := val_ne (hstep (i+2*k))
    have h03k := val_ne (h3 i)
    simp only [goodAt, outer, inner, w, per, gap, Fin.val_zero, Nat.max_zero,
      Nat.zero_max, Nat.min_zero, Nat.zero_min, Nat.sub_zero, Nat.sub_self, Nat.add_zero,
      Nat.add_sub_cancel]
    rw [show i+(k+1) = i+k+1 by omega, show i+(k+k) = i+k+k by omega,
      show i+(k+k+k) = i+3*k by omega]
    rw [show i+2*k+k = i+3*k by omega, show i+2*k = i+k+k by omega] at h2k3k
    omega
  let l (v : Vertex n) : Fin 3 := if v.2 then c v.1.val else 0
  have hl : (fun v => (l v).val) = wordLabel w := by
    funext v
    rcases v with ⟨z, b⟩
    cases b <;> rfl
  exact ⟨l, hl ▸ goodWord_admissible hk hn hw, fun _ => rfl⟩

/-- A proper coloring at jumps 1, 3 and k gives a gap labelling with zero inner labels. -/
theorem inner_transfer {n k : ℕ} (hk : 0 < k) (hn : 2*k < n)
    (c : ℕ → Fin 3) (per : ∀ i, c (i%n) = c i)
    (h1 : ∀ i, c i ≠ c (i+1)) (hstep : ∀ i, c i ≠ c (i+k))
    (h3 : ∀ i, c i ≠ c (i+3)) :
    ∃ l : Vertex n → Fin 3, Admissible (petersen n k) (fun v => (l v).val) ∧
      ∀ z : ZMod n, l (z,true) = 0 := by
  let w (i : ℕ) : Col := (c i,0)
  have hw : GoodWord n k w := by
    intro j
    let i := j.val
    change goodAt k (fun t => w ((i+t)%n))
    have hleft := val_ne (h1 (i+(k-1)))
    have hmid := val_ne (h1 (i+k))
    have hright := val_ne (h1 (i+(k+1)))
    have hcross := val_ne (h3 (i+(k-1)))
    have hinner := val_ne (hstep (i+k))
    simp only [goodAt, outer, inner, w, per, gap, Fin.val_zero, Nat.max_zero,
      Nat.zero_max, Nat.min_zero, Nat.zero_min, Nat.sub_zero, Nat.add_sub_cancel]
    rw [show i+(k+k) = i+k+k by omega]
    rw [show i+(k-1)+1 = i+k by omega] at hleft
    rw [show i+k+1 = i+(k+1) by omega] at hmid
    rw [show i+(k+1)+1 = i+(k+1+1) by omega] at hright
    rw [show i+(k-1)+3 = i+(k+1+1) by omega] at hcross
    omega
  let l (v : Vertex n) : Fin 3 := if v.2 then 0 else c v.1.val
  have hl : (fun v => (l v).val) = wordLabel w := by
    funext v
    rcases v with ⟨z, b⟩
    cases b <;> rfl
  exact ⟨l, hl ▸ goodWord_admissible hk hn hw, fun _ => rfl⟩

/-- At order \(2k+1\), doubling the index and exchanging layers sends step \(k\) to step two. -/
theorem diagonal_transfer {k : ℕ} (_hk : 0 < k)
    (h : HasGapLabeling (petersen (2*k+1) 2) 3) :
    HasGapLabeling (petersen (2*k+1) k) 3 := by
  let n := 2*k+1
  let f (v : Vertex n) : Vertex n := (2*v.1, !v.2)
  have hzero : (2 : ZMod n) * (k : ZMod n) + 1 = 0 := by
    simpa only [n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_self (2*k+1))
  have hsign : (2 : ZMod n) * (k : ZMod n) = -1 := by
    linear_combination hzero
  have hinv : -(k : ZMod n) * 2 = 1 := by linear_combination -hsign
  have same (x y : ZMod n) : 2*x = 2*y ↔ x = y := by
    constructor
    · intro hxy
      have eq := congrArg (fun z => -(k : ZMod n) * z) hxy
      simpa only [← mul_assoc, hinv, one_mul] using eq
    · rintro rfl
      rfl
  have edges (v u : Vertex n) :
      (petersen n k).Adj v u ↔ (petersen n 2).Adj (f v) (f u) := by
    rcases v with ⟨x, b⟩
    rcases u with ⟨y, c⟩
    cases b <;> cases c
    · change (x ≠ y ∧ (y = x-1 ∨ y = x+1)) ↔
        (2*x ≠ 2*y ∧ (2*y = 2*x-2 ∨ 2*y = 2*x+2))
      have hs : 2*(x-1) = 2*x-2 := by ring
      have ha : 2*(x+1) = 2*x+2 := by ring
      rw [← hs, ← ha]
      simp only [ne_eq, same]
    · change y = x ↔ 2*y = 2*x
      exact (same y x).symm
    · change y = x ↔ 2*y = 2*x
      exact (same y x).symm
    · change (x ≠ y ∧ (y = x-(k : ZMod n) ∨ y = x+(k : ZMod n))) ↔
        (2*x ≠ 2*y ∧ (2*y = 2*x-1 ∨ 2*y = 2*x+1))
      have hs : 2*(x-(k : ZMod n)) = 2*x+1 := by rw [mul_sub, hsign]; ring
      have ha : 2*(x+(k : ZMod n)) = 2*x-1 := by rw [mul_add, hsign]; ring
      rw [← hs, ← ha]
      simp only [ne_eq, same, or_comm]
  have surj : Function.Surjective f := by
    rintro ⟨y, b⟩
    refine ⟨(-(k : ZMod n)*y,!b), ?_⟩
    have hleft : (2 : ZMod n) * (-(k : ZMod n)*y) = y := by
      rw [← mul_assoc, mul_comm (2 : ZMod n), hinv, one_mul]
    exact Prod.ext hleft (Bool.not_not b)
  obtain ⟨l, range, hrange, hproper⟩ := h
  refine ⟨fun v => l (f v), fun v => range (f v), ?_,
    fun v u hedge => hproper _ _ ((edges v u).mp hedge)⟩
  intro v
  obtain ⟨⟨x,y,hx,hy,hgap⟩, hbound⟩ := hrange (f v)
  obtain ⟨u, rfl⟩ := surj x
  obtain ⟨w, rfl⟩ := surj y
  exact ⟨⟨u,w,(edges v u).mpr hx,(edges v w).mpr hy,hgap⟩,
    fun a b ha hb => hbound _ _ ((edges v a).mp ha) ((edges v b).mp hb)⟩

end PetersenGap.Character
