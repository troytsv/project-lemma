import Window

namespace PetersenGap

private def stripColor (j c : ℕ) : Col :=
  if j < 4 then (⟨(j+c)%2, by omega⟩, 1) else
  match j with
  | 4 => if c = 0 then (2,1) else (2,2)
  | 5 => if c = 0 then (1,0) else (0,2)
  | 6 => if c = 0 then (0,2) else (2,2)
  | 7 => if c = 0 then (2,2) else (1,2)
  | _ => if c = 0 then (1,2) else (0,1)

def stripWord (k i : ℕ) : Col := stripColor ((i/k)%9) ((i%k)%2)

private theorem strip_at {k j r : ℕ} (hk : 0 < k) (hr : r < k) :
    stripWord k (j*k+r) = stripColor (j%9) (r%2) := by
  unfold stripWord
  rw [mul_comm j k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem strip_at_mod {k j r : ℕ} (hk : 0 < k) (hr : r < k) :
    stripWord k ((j*k+r)%(9*k)) = stripColor (j%9) (r%2) := by
  have hb : j%9*k+r < 9*k := by
    have h₁ : j%9+1 ≤ 9 := by omega
    have h₂ := Nat.mul_le_mul_right k h₁
    rw [Nat.add_mul, one_mul] at h₂
    omega
  have h : (j*k+r)%(9*k) = j%9*k+r := by
    calc
      _ = ((j%9*k+r) + (j/9)*(9*k))%(9*k) := by
        congr 1
        calc
          j*k+r = (j%9+9*(j/9))*k+r := by rw [Nat.mod_add_div]
          _ = _ := by ring
      _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [h, strip_at hk hr, Nat.mod_mod]

private def sampleCol (k r : ℕ) : ℕ :=
  if r = 0 then 0 else if r+1=k then 6 else if r+2=k then 5 else
    if r%2=0 then 2 else 1

private theorem sample_properties {k r : ℕ} (hk : 3 ≤ k) (hr : r < k) (ho : k%2=1) :
    let c := sampleCol k r
    c < 7 ∧ c%2 = r%2 ∧ (c=0 ↔ r=0) ∧ (c+1=7 ↔ r+1=k) ∧ (c+2=7 ↔ r+2=k) := by
  unfold sampleCol
  split_ifs <;> omega

private theorem strip_vertical {k j r c h : ℕ} (hk : 3 ≤ k) (hr : r < k) (hc : c < 7)
    (hp : r%2 = c%2) :
    stripWord k ((j*k+r+h*k)%(9*k)) =
      stripWord 7 ((j*7+c+h*7)%63) := by
  rw [show j*k+r+h*k = (j+h)*k+r by ring, show j*7+c+h*7 = (j+h)*7+c by ring]
  rw [strip_at_mod (by omega : 0 < k) hr, show 63 = 9*7 by decide,
      strip_at_mod (by decide : 0 < 7) hc, hp]

private theorem strip_before {k j r c : ℕ} (hk : 3 ≤ k) (hr : r < k) (hc : c < 7)
    (ho : k%2=1) (hp : r%2 = c%2) (hz : c=0 ↔ r=0) :
    stripWord k ((j*k+r+(k-1))%(9*k)) =
      stripWord 7 ((j*7+c+(7-1))%63) := by
  by_cases h : r=0
  · have h' := hz.mpr h
    rw [h,h', Nat.add_zero, Nat.add_zero,
      strip_at_mod (by omega : 0 < k) (by omega : k-1 < k),
      show 63 = 9*7 by decide, strip_at_mod (by decide : 0 < 7) (by decide : 7-1<7)]
    congr 1
    omega
  · have h' : c ≠ 0 := fun h0 => h (hz.mp h0)
    rw [show j*k+r+(k-1) = (j+1)*k+(r-1) by rw [Nat.add_mul, one_mul]; omega,
      show j*7+c+(7-1) = (j+1)*7+(c-1) by omega,
      strip_at_mod (by omega : 0 < k) (by omega : r-1 < k),
      show 63 = 9*7 by decide, strip_at_mod (by decide : 0 < 7) (by omega : c-1<7)]
    congr 1
    omega

private theorem strip_after {k j r c d : ℕ} (hk : 3 ≤ k) (hr : r < k) (hc : c < 7)
    (ho : k%2=1) (hp : r%2=c%2) (hd : d ≤ 2) (hw : (r+d<k ↔ c+d<7)) :
    stripWord k ((j*k+r+(k+d))%(9*k)) =
      stripWord 7 ((j*7+c+(7+d))%63) := by
  by_cases h : r+d<k
  · have h' := hw.mp h
    rw [show j*k+r+(k+d)=(j+1)*k+(r+d) by ring,
        show j*7+c+(7+d)=(j+1)*7+(c+d) by ring,
        strip_at_mod (by omega : 0<k) h,
        show 63=9*7 by decide, strip_at_mod (by decide : 0<7) h']
    congr 1
    omega
  · have h' : ¬ c+d<7 := fun h0 => h (hw.mpr h0)
    rw [show j*k+r+(k+d)=(j+2)*k+(r+d-k) by rw [Nat.add_mul, two_mul]; omega,
        show j*7+c+(7+d)=(j+2)*7+(c+d-7) by omega,
        strip_at_mod (by omega : 0<k) (by omega : r+d-k<k),
        show 63=9*7 by decide, strip_at_mod (by decide : 0<7) (by omega : c+d-7<7)]
    congr 1
    omega

private theorem good_seven : GoodWord 63 7 (stripWord 7) := by decide +kernel

theorem strip_exists {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) :
    ∃ w, GoodWord (9*k) k w ∧ ∀ i < 3*k+2, w i = alt i := by
  have parity : k%2=1 := by obtain ⟨a,ha⟩ := ho; omega
  refine ⟨stripWord k, ?_, ?_⟩
  · intro i
    let j := i.val/k
    let r := i.val%k
    let c := sampleCol k r
    have hdecomp : j*k+r=i.val := by
      dsimp [j,r]
      rw [mul_comm, Nat.div_add_mod]
    have hj : j < 9 := (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt
    have hr : r < k := Nat.mod_lt _ (by omega)
    obtain ⟨hc,hpar,hzero,hlast,hnear⟩ := sample_properties hk hr parity
    have hb : j*7+c<63 := by omega
    have hbefore := strip_before (j:=j) hk hr hc parity hpar.symm hzero
    have hafter1 := strip_after (j:=j) hk hr hc parity hpar.symm (d:=1) (by decide) (by omega)
    have hafter2 := strip_after (j:=j) hk hr hc parity hpar.symm (d:=2) (by decide) (by omega)
    have hvert (h : ℕ) := strip_vertical (j:=j) (h:=h) hk hr hc hpar.symm
    have hs := good_seven ⟨j*7+c,hb⟩
    change goodAt 7 (fun t => stripWord 7 ((j*7+c+t)%63)) at hs
    change goodAt k (fun t => stripWord k ((i.val+t)%(9*k)))
    rw [← hdecomp]
    unfold goodAt outer inner at hs ⊢
    simp only [show k+1-1=k by omega, Nat.sub_self,
      show k+1+1=k+2 by omega, show k+k=2*k by omega,
      show 2*k-k=k by omega, show 2*k+k=3*k by omega, Nat.add_zero]
    have v0 := hvert 0
    have v1 := hvert 1
    have v2 := hvert 2
    have v3 := hvert 3
    norm_num only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at v0 v1
    rw [hbefore, hafter1, hafter2, v0, v1, v2, v3]
    simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.add_zero] using hs
  · intro i hi
    have hrow : i/k < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    unfold stripWord
    rw [Nat.mod_eq_of_lt (by omega : i/k < 9)]
    unfold stripColor
    rw [ite_eq_left hrow]
    apply Prod.ext
    · apply Fin.ext
      change (i/k+i%k%2)%2=i%2
      calc
        _ = ((i/k)*k+i%k)%2 := by
          rw [Nat.add_mod (i/k) (i%k%2), Nat.add_mod ((i/k)*k) (i%k), Nat.mul_mod,
            parity, mul_one, Nat.mod_mod, Nat.mod_mod]
        _ = i%2 := by rw [mul_comm, Nat.div_add_mod]
    · rfl

#print axioms strip_exists
end PetersenGap
