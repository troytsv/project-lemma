import HostCertificates

namespace Design13.HostParity
open Cyclic TripleDeck

/-- The family is queried on every actual four-set of the labelled thirteen points. -/
def exactFour (D : List Nat) : Prop :=
  ∀ q ∈ subsets 13 4, count D q = 6

private theorem hits_as_sum (L : List Nat) (b : Nat) :
    total L (fun q => (q &&& b == q).toNat) = degree L b := by
  induction L with
  | nil => rfl
  | cons q tail ih =>
    cases h : (q &&& b == q) <;> simp [total_cons,degree,h,ih,Nat.add_comm]

private theorem exchange (L D : List Nat) :
    total L (count D) = total D (degree L) := by
  induction D with
  | nil =>
    have hz : count [] = fun _ => 0 := by funext q; rfl
    rw [hz]
    induction L with
    | nil => rfl
    | cons q L ih =>
      change 0 + total L (fun _ => 0) = 0
      change total L (fun _ => 0) = 0 at ih
      simpa only [Nat.zero_add] using ih
  | cons b tail ih =>
    have h := total_congr (rs:=L) (f:=count (b::tail))
      (g:=fun q => (q &&& b == q).toNat + count tail q) (fun q _ => by
        simp only [count,List.countP_cons]
        split <;> rename_i h <;> simp [h,Nat.add_comm])
    rw [h,total_add,ih,hits_as_sum,total_cons]

private theorem parity_transfer (c : Certificate) (D : List Nat)
    (h : ∀ b ∈ D, degree (tests c) b % 2 = (isHost c b).toNat) :
    total D (degree (tests c)) % 2 = (D.countP (isHost c)) % 2 := by
  induction D with
  | nil => rfl
  | cons b tail ih =>
    have hb := h b (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    rw [total_cons,List.countP_cons]
    cases hc : isHost c b <;> simp [hc] at * <;> omega

theorem even_physical_of_sound (c : Certificate) (cert : sound c = true)
    (D : List Nat) (hdom : ∀ b ∈ D, b ∈ subsets 13 6) (hdesign : exactFour D) :
    (D.countP (isHost c)) % 2 = 0 := by
  simp only [sound,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at cert
  obtain ⟨⟨hqs,hc⟩,_⟩ := cert
  have hx := parity_transfer c D (fun b hh => hc b (hdom b hh))
  rw [← exchange] at hx
  have hs := total_congr (rs:=tests c) (f:=count D) (g:=fun _ => 6)
    (fun q hq => hdesign q (hqs q hq))
  rw [hs] at hx
  have const (L : List Nat) : total L (fun _ => 6) = 6 * L.length := by
    induction L with
    | nil => rfl
    | cons q tail ih => rw [total_cons,ih,List.length_cons,Nat.mul_succ]; omega
  rw [const] at hx
  omega

/-- This statement applies to arbitrary simple families picked among the physical six-sets. -/
theorem even_physical_hosts (pick : Nat → Bool) (h : exactFour (physical pick)) :
    ((physical pick).countP (isHost tableII)) % 2 = 0 ∧
    ((physical pick).countP (isHost tableIII)) % 2 = 0 := by
  have hh : ∀ b ∈ physical pick, b ∈ subsets 13 6 := fun _ hb => (List.mem_filter.mp hb).1
  exact ⟨even_physical_of_sound tableII first_sound _ hh h,
    even_physical_of_sound tableIII second_sound _ hh h⟩

private theorem count_developed (c : Certificate) (cert : sound c = true)
    (S : List Nat) (hs : ∀ b ∈ S, b ∈ representatives 6) :
    (developed S).countP (isHost c) = 13 * S.countP (isHost c) := by
  simp only [sound,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  induction S with
  | nil => rfl
  | cons b ss ih =>
    have hb := cert.2 b (hs b (by simp))
    have ht := ih (fun x hx => hs x (by simp [hx]))
    have ho : (orbit b).countP (isHost c) = if isHost c b then 13 else 0 := by
      cases hx : isHost c b with
      | false =>
        have hz : (orbit b).filter (isHost c) = [] := List.filter_eq_nil_iff.mpr (fun a ha hh => by
          rw [(hb a ha).trans hx] at hh
          contradiction)
        rw [List.countP_eq_length_filter,hz]
        rfl
      | true =>
        have hy := List.filter_eq_self.mpr (fun a ha => (hb a ha).trans hx)
        rw [List.countP_eq_length_filter,hy]
        simp [orbit]
    change ((orbit b ++ developed ss).countP _) = _
    rw [List.countP_append,ht,ho,List.countP_cons]
    cases isHost c b <;> simp [Nat.mul_add,Nat.add_comm]

/-- In a translation-invariant family, count the selected six-set orbits in each host. -/
theorem even_cyclic_hosts (pick : Nat → Bool) (invar : invariant pick)
    (h : exactFour (physical pick)) :
    (((representatives 6).filter pick).countP (isHost tableII)) % 2 = 0 ∧
    (((representatives 6).filter pick).countP (isHost tableIII)) % 2 = 0 := by
  have hp := physical_perm pick invar
  have hh : ∀ b ∈ (representatives 6).filter pick, b ∈ representatives 6 := fun _ hb => (List.mem_filter.mp hb).1
  obtain ⟨a,b⟩ := even_physical_hosts pick h
  rw [hp.countP_eq _,count_developed tableII first_sound _ hh] at a
  rw [hp.countP_eq _,count_developed tableIII second_sound _ hh] at b
  omega

#print axioms even_physical_hosts
#print axioms even_cyclic_hosts
end Design13.HostParity
