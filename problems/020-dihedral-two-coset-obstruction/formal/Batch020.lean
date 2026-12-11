import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OneOverlap020.Certificate

def hitFactor (divs : List Nat) (x : Nat) : Bool := divs.any fun d => x % d == 0

def mulMod (n x y : Nat) := x*y % n

def scan (n : Nat) (divs : List Nat) (test : Nat → Nat → Bool) (z : Nat) :
    List Nat → Nat → Option Nat
  | [], acc => if mulMod n acc z == 1 then some z else none
  | x :: xs, acc => if hitFactor divs x then scan n divs test z xs acc else
    match scan n divs test z xs (mulMod n acc x) with
    | none => none
    | some t => if test x (mulMod n t acc) then none else some (mulMod n t x)

private theorem cast_mulMod {n x y : Nat} : (mulMod n x y : ZMod n) = (x : ZMod n) * y := by
  simp [mulMod]

private theorem impossible_factor {n x y : Nat} {divs : List Nat}
    (hd : ∀ d ∈ divs, 1 < d ∧ d ∣ n) (hx : hitFactor divs x = true)
    (hi : (x : ZMod n)*y = 1) : False := by
  obtain ⟨d, hm, he⟩ := List.any_eq_true.mp hx
  have xd : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp he)
  obtain ⟨hlt, dn⟩ := hd d hm
  have hnat : x*y ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hi)
  have hh := hnat.of_dvd dn
  have xdy := dvd_mul_of_dvd_left xd y
  change x*y % d = 1 % d at hh
  rw [Nat.mod_eq_zero_of_dvd xdy, Nat.mod_eq_of_lt hlt] at hh
  omega

/-- An accepted block rejects every bounded modular inverse in its enumerated domain. -/
theorem scan_sound {n : Nat} (divs : List Nat)
    (hd : ∀ d ∈ divs, 1 < d ∧ d ∣ n) (test : Nat → Nat → Bool) (z : Nat)
    (xs : List Nat) (acc out : Nat) (ok : scan n divs test z xs acc = some out) :
    (acc : ZMod n) * out = 1 ∧ ∀ x ∈ xs, ∀ y < n, (x : ZMod n)*y = 1 → test x y = false := by
  induction xs generalizing acc out with
  | nil =>
    simp only [scan] at ok
    split at ok
    next h =>
      have hz : mulMod n acc z = 1 := beq_iff_eq.mp h
      have hc := congrArg (fun k : Nat => (k : ZMod n)) hz
      simp only [Option.some.injEq] at ok
      subst out
      exact ⟨by simpa [cast_mulMod] using hc, by simp⟩
    next => contradiction
  | cons x xs ih =>
    by_cases hf : hitFactor divs x = true
    · simp only [scan, hf, ite_true] at ok
      obtain ⟨hi,hs⟩ := ih acc out ok
      refine ⟨hi, ?_⟩
      intro w hw y hy hwy
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (impossible_factor hd hf hwy).elim
      · exact hs w hw y hy hwy
    · simp only [scan, Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at ok
      cases he : scan n divs test z xs (mulMod n acc x) with
      | none => simp [he] at ok
      | some inv =>
        cases hfail : test x (mulMod n inv acc) with
        | true => simp [he, hfail] at ok
        | false =>
          have eqout : mulMod n inv x = out := by simpa [he,hfail] using ok
          obtain ⟨hroot, hrest⟩ := ih _ _ he
          rw [cast_mulMod] at hroot
          subst out
          refine ⟨by rw [cast_mulMod]; convert hroot using 1; ring, ?_⟩
          intro w hw y hy hwy
          rcases List.mem_cons.mp hw with rfl | hw
          · have hi : (y : ZMod n) = (mulMod n inv acc : ZMod n) := by
              rw [cast_mulMod]
              calc _ = (y : ZMod n) * ((acc : ZMod n) * w * inv) := by rw [hroot, mul_one]
                   _ = ((w : ZMod n)*y) * (inv*acc) := by ring
                   _ = _ := by rw [hwy, one_mul]
            have hnat := (ZMod.natCast_eq_natCast_iff ..).mp hi
            change y % n = mulMod n inv acc % n at hnat
            rw [Nat.mod_eq_of_lt hy] at hnat
            simp only [mulMod, Nat.mod_mod] at hnat
            rwa [hnat]
          · exact hrest w hw y hy hwy

end OneOverlap020.Certificate


