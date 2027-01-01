import ShiftPair

/-! A covering triple on 6r positions when r is even. The jump d is two
modulo six and has odd additive order modulo the word length. -/
namespace TriplePeriod.RotationCount.Stride.Parity

open Finset
noncomputable section

variable {n r d : ℕ}

/-- Multiplying an admissible jump by four lets the length double. -/
theorem jump (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, d % 6 = 2 ∧ ∃ w : ℕ, n ∣ (2*w+1)*d := by
  suffices aux : ∀ b a : ℕ, 0 < a → a ≤ b →
      ∃ d : ℕ, d % 6 = 2 ∧ ∃ w : ℕ, a ∣ (2*w+1)*d from aux n n hn le_rfl
  intro b
  induction b with
  | zero => intro a ha h; omega
  | succ b ih =>
    intro a ha h
    by_cases even : a = 2*(a/2)
    · obtain ⟨d, hd, w, k, hk⟩ := ih (a/2) (by omega) (by omega)
      refine ⟨4*d, by omega, w, 2*k, ?_⟩
      calc
        (2*w+1)*(4*d) = 4*((2*w+1)*d) := Nat.mul_left_comm _ _ _
        _ = (4*(a/2))*k := by rw [hk, Nat.mul_assoc]
        _ = (a*2)*k := by rw [show 4*(a/2) = a*2 by omega]
        _ = a*(2*k) := Nat.mul_assoc _ _ _
    · refine ⟨2, by decide, a/2, 2, ?_⟩
      rw [show 2*(a/2)+1 = a by omega]

def sum6 (r : ℕ) (f : ℕ → Bit) (s : ℕ) : Bit :=
  ∑ i ∈ range r, f (s+6*i)

private theorem evenConst (k : ℕ) (b : Bit) : (∑ _i ∈ range (2*k), b) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      zero_add, bit_self]

theorem evenSum (hr : r % 2 = 0) (b : Bit) : (∑ _i ∈ range r, b) = 0 := by
  have res := evenConst (r/2) b
  rwa [show 2*(r/2) = r by omega] at res

theorem six (len : n = 6*r) (x : Word n) (s : ℕ) :
    sum6 r (fun t => x (t : ZMod n)) (s+6) = sum6 r (fun t => x (t : ZMod n)) s := by
  let f (i : ℕ) := x ((s+6*i : ℕ) : ZMod n)
  have last : f r = f 0 := by
    dsimp only [f]
    rw [← len, Nat.cast_add s n, ZMod.natCast_self, add_zero, Nat.mul_zero, Nat.add_zero]
  have eq := (sum_range_succ' f r).symm.trans (sum_range_succ f r)
  rw [last] at eq
  have suc (i : ℕ) : f (i+1) = x ((s+6+6*i : ℕ) : ZMod n) := by
    dsimp only [f]
    rw [show s+6*(i+1) = s+6+6*i by omega]
  simp only [suc] at eq
  exact add_right_cancel eq

theorem repeat6 (f : ℕ → Bit) (rep : ∀ s, f (s+6) = f s) (s i : ℕ) :
    f (s+6*i) = f s := by
  induction i with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ i ih => rw [show s+6*(i+1) = s+6*i+6 by omega, rep, ih]

def E (n r d s : ℕ) : Word n →ₗ[Bit] Bit where
  toFun x := sum6 r (fun t => chord n d t x) s
  map_add' x y := by
    unfold sum6
    simp only [map_add, sum_add_distrib]
  map_smul' a x := by
    change (∑ i ∈ range r, chord n d (s+6*i) (a • x)) =
      a • (∑ i ∈ range r, chord n d (s+6*i) x)
    rw [smul_sum]
    exact sum_congr rfl fun i _ => map_smul (chord n d (s+6*i)) a x

/-- The reading on a residue class is the sum of two ordinary column totals. -/
theorem columns (len : n = 6*r) (hd : d % 6 = 2) (x : Word n) (s : ℕ) :
    E n r d s x = sum6 r (fun t => x (t : ZMod n)) s +
      sum6 r (fun t => x (t : ZMod n)) (s+2) := by
  let p := sum6 r (fun t => x (t : ZMod n))
  have jumpP : p (s+d) = p (s+2) := by
    rw [show s+d = s+2+6*(d/6) by omega]
    exact repeat6 p (six len x) _ _
  change (∑ i ∈ range r, chord n d (s+6*i) x) = p s + p (s+2)
  rw [← jumpP]
  dsimp only [p, sum6]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [value, show s+6*i+d = s+d+6*i by omega]

theorem repeatE (len : n = 6*r) (hd : d % 6 = 2) (x : Word n) (s : ℕ) :
    E n r d (s+6) x = E n r d s x := by
  rw [columns len hd, columns len hd, six len x s, show s+6+2 = s+2+6 by omega,
    six len x (s+2)]

private theorem phaseE (len : n = 6*r) (hd : d % 6 = 2) (x : Word n) (s : ℕ) :
    E n r d (s+4) x = E n r d s x + E n r d (s+2) x := by
  rw [columns len hd, columns len hd, columns len hd, show s+4+2 = s+6 by omega,
    show s+2+2 = s+4 by omega, six len x s]
  exact (show ∀ a b c : Bit, c+a = (a+b)+(b+c) by decide) _ _ _

/-- When both aggregate checks vanish everywhere an odd cycle still forces
an adjacent agreement. -/
private theorem agreement (hd : ∃ w : ℕ, n ∣ (2*w+1)*d) (x : Word n) :
    ∃ s, chord n d s x + chord n d (s+3) x = 0 := by
  obtain ⟨w, hw⟩ := hd
  by_contra no
  let g := fun s => chord n 3 s x
  have flip (s : ℕ) : g (s+d) = g s + 1 := by
    have one := (bit_cases (chord n d s x + chord n d (s+3) x)).resolve_left
      (fun h => no ⟨s, h⟩)
    dsimp only [g]
    rw [value, value, show s+d+3 = s+3+d by omega]
    rw [value, value] at one
    exact (show ∀ a b c e : Bit, a+b+(c+e) = 1 → b+e = a+c+1 by decide) _ _ _ _ one
  have same (i : ℕ) : g (2*i*d) = g 0 := by
    induction i with
    | zero => rw [Nat.mul_zero, Nat.zero_mul]
    | succ i ih =>
      rw [Nat.mul_succ, Nat.add_mul, Nat.two_mul d, ← Nat.add_assoc,
        flip, flip, ih, add_assoc, bit_self, add_zero]
  have back : g ((2*w+1)*d) = g 0 := by
    dsimp only [g]
    rw [value, value, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hw,
      Nat.cast_zero, Nat.zero_add, zero_add]
  rw [Nat.add_mul, Nat.one_mul, flip, same] at back
  exact (show ∀ a : Bit, a+1 ≠ a by decide) _ back

private theorem align (f : ℕ → Bit) (cycle : ∀ s, f (s+4) = f s + f (s+2)) :
    (∀ s, f s = 0) ∨ ∃ s, f s = 1 ∧ f (s+2) = 0 ∧ f (s+4) = 1 := by
  by_cases nz : ∃ i, f i = 1
  · right
    obtain ⟨i, hi⟩ := nz
    rcases bit_cases (f (i+2)) with zero | one
    · exact ⟨i, hi, zero, by rw [cycle, hi, zero, add_zero]⟩
    · have z : f (i+2+2) = 0 := by
        rw [show i+2+2 = i+4 by omega, cycle i, hi, one, bit_self]
      exact ⟨i+2, one, z, by rw [cycle (i+2), one, z, add_zero]⟩
  · exact Or.inl fun i => (bit_cases _).resolve_right fun h => nz ⟨i,h⟩

/-- Two scales of parity followed by one comparison. -/
private theorem chooseIndex (hr : r % 2 = 0) (y e : ℕ → Bit)
    (sum : ∀ s, e s = sum6 r y s) (per : ∀ s, e (s+6) = e s)
    (cyc : ∀ s, e (s+4) = e s + e (s+2)) (someEq : ∃ s, y s + y (s+3) = 0) :
    ∃ s, e (s+2) + e (s+2+3) = 0 ∧ e (s+4) = 0 ∧ y s + y (s+3) = 0 := by
  let f (s : ℕ) := e s + e (s+3)
  have perF (s : ℕ) : f (s+3) = f s := by
    dsimp only [f]
    rw [show s+3+3 = s+6 by omega, per, add_comm]
  have cycF (s : ℕ) : f (s+4) = f s + f (s+2) := by
    dsimp only [f]
    rw [show s+4+3 = s+3+4 by omega, cyc (s+3), cyc s, show s+3+2 = s+2+3 by omega]
    exact (show ∀ a b c d : Bit, a+b+(c+d) = a+c+(b+d) by decide) _ _ _ _
  change ∃ s, f (s+2) = 0 ∧ e (s+4) = 0 ∧ y s + y (s+3) = 0
  by_contra fail
  have bad (s : ℕ) (hf : f (s+2) = 0) (he : e (s+4) = 0) : y s + y (s+3) = 1 :=
    (bit_cases _).resolve_left fun h => fail ⟨s,hf,he,h⟩
  have bad6 (s : ℕ) (hf : f (s+2) = 0) (he : e (s+4) = 0) (i : ℕ) :
      y (s+6*i) + y (s+6*i+3) = 1 := by
    apply bad
    · rw [show s+6*i+2 = s+2+6*i by omega,
        repeat6 f (fun t => by rw [show t+6 = t+3+3 by omega, perF (t+3), perF]), hf]
    · rw [show s+6*i+4 = s+4+6*i by omega, repeat6 e per, he]
  have vanishes (s : ℕ) (hf : f (s+2) = 0) (he : e (s+4) = 0) : f s = 0 := by
    dsimp only [f]
    rw [sum s, sum (s+3), sum6, sum6, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) (evenSum hr 1)
    intro i _
    rw [show s+3+6*i = s+6*i+3 by omega]
    exact bad6 s hf he i
  rcases align f cycF with zf | ⟨s,h0,h2,h4⟩
  · rcases align e cyc with ze | ⟨s,_,h2,h4⟩
    · obtain ⟨s,hs⟩ := someEq
      exact fail ⟨s,zf _,ze _,hs⟩
    · let t := s+4
      have ht : e t = 1 := h4
      have hnext : e (t+4) = 0 := by
        dsimp only [t]
        rw [show s+4+4 = s+2+6 by omega, per, h2]
      have he3 (u : ℕ) : e (u+3) = e u :=
        (show ∀ a b : Bit, a+b = 0 → b = a by decide) _ _ (zf u)
      have next3 : e (t+3+4) = 0 := by rw [show t+3+4 = t+4+3 by omega, he3, hnext]
      have same (i : ℕ) : y (t+6*i) = y t := by
        induction i with
        | zero => rw [Nat.mul_zero, Nat.add_zero]
        | succ i ih =>
          have u := bad6 t (zf _) hnext i
          have v := bad6 (t+3) (zf _) next3 i
          rw [show t+3+6*i = t+6*i+3 by omega] at v
          rw [show t+6*(i+1) = t+6*i+3+3 by omega]
          exact ((show ∀ a b c : Bit, a+b=1 → b+c=1 → c=a by decide) _ _ _ u v).trans ih
      have vanish : e t = 0 := by
        rw [sum, sum6]
        exact (sum_congr rfl (fun i _ => same i)).trans (evenSum hr (y t))
      exact zero_ne_one (vanish.symm.trans ht)
  · rcases bit_cases (e (s+4)) with z | one
    · exact zero_ne_one ((vanishes s h2 z).symm.trans h0)
    · have z : e (s+3+4) = 0 := by
        rw [show s+3+4 = s+4+3 by omega]
        exact (show ∀ a b : Bit, a = 1 → a+b = 1 → b = 0 by decide) _ _ one h4
      have h2' : f (s+3+2) = 0 := by rw [show s+3+2 = s+2+3 by omega, perF, h2]
      exact zero_ne_one ((vanishes (s+3) h2' z).symm.trans ((perF s).trans h0))

def tripleMap (n r d : ℕ) : Word n →ₗ[Bit] Bit × Bit × Bit :=
  (E n r d 2 + E n r d 5).prod ((E n r d 4).prod (chord n d 0 + chord n d 3))

theorem read_three (x : Word n) (r d s : ℕ) :
    tripleMap n r d (move s x) =
      (E n r d (s+2) x + E n r d (s+5) x, E n r d (s+4) x,
        chord n d s x + chord n d (s+3) x) := by
  have shifted (t : ℕ) : E n r d t (move s x) = E n r d (s+t) x := by
    change (∑ i ∈ range r, chord n d (t+6*i) (move s x)) =
      ∑ i ∈ range r, chord n d (s+t+6*i) x
    apply sum_congr rfl
    intro i _
    rw [read_shift, Nat.add_assoc]
  change (E n r d 2 (move s x) + E n r d 5 (move s x), E n r d 4 (move s x),
    chord n d 0 (move s x) + chord n d 3 (move s x)) = _
  rw [shifted, shifted, shifted, read_shift, read_shift, Nat.add_zero s]

theorem covers (len : n = 6*r) (hr : r % 2 = 0) (hd : d % 6 = 2)
    (oddOrder : ∃ w : ℕ, n ∣ (2*w+1)*d) : Covers (LinearMap.ker (tripleMap n r d)) := by
  intro x
  obtain ⟨s, h₁, h₂, h₃⟩ := chooseIndex hr (fun i => chord n d i x) (fun i => E n r d i x)
    (fun _ => rfl) (repeatE len hd x) (phaseE len hd x) (agreement oddOrder x)
  refine ⟨s, LinearMap.mem_ker.mpr ?_⟩
  change tripleMap n r d (move s x) = ((0 : Bit), (0 : Bit), (0 : Bit))
  rw [read_three, show s+5 = s+2+3 by omega, h₁, h₂, h₃]

end
end TriplePeriod.RotationCount.Stride.Parity
