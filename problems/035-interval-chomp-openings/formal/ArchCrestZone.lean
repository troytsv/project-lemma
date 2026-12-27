import ArchCrestRead
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CrestRead
open Profile
theorem constant {f : Nat → Joint} {v w : Joint} {p : Tip} {t : Nat}
    (loop : stride v v t=t) (finish : doneAt v v w p t=1)
    (u : f 1=w) (h : ∀ j, 2≤j → j≤3+2*m → f j=v) : inside f p m t=1 := by
  induction m with
  | zero =>
    rw [inside,h 3 (by omega) (by omega),h 2 (by omega) (by omega),u]
    exact finish
  | succ m ih =>
    rw [inside,h (3+2*m+2) (by omega) (by omega),h (3+2*m+1) (by omega) (by omega),loop]
    exact ih fun j l b=>h j l (by omega)

theorem close108 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m 108=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close81 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m 81=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close392 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m 392=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close92 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m 92=1 := by
  cases m with
  | zero =>
    rw [inside,u 3 (by omega) (by omega),u 2 (by omega) (by omega),u 1 (by omega) (by omega)]
    decide +kernel
  | succ m =>
    rw [inside,u (3+2*m+2) (by omega) (by omega),u (3+2*m+1) (by omega) (by omega),
      show stride first first 92=392 by decide +kernel]
    exact close392 m fun j l h=>u j l (by omega)

theorem close88 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m 88=1 := by
  cases m with
  | zero =>
    rw [inside,u 3 (by omega) (by omega),u 2 (by omega) (by omega),u 1 (by omega) (by omega)]
    decide +kernel
  | succ m =>
    rw [inside,u (3+2*m+2) (by omega) (by omega),u (3+2*m+1) (by omega) (by omega),
      show stride first first 88=392 by decide +kernel]
    exact close392 m fun j l h=>u j l (by omega)

structure Band (f : Nat → Joint) (j n : Nat) : Prop where
  high : ∀ x, j<x → x≤n → f x=pair
  atPos : ∀ x, x=j → x≤n → f x=cross
  low : ∀ x, 1≤x → x<j → f x=first

theorem Band.trim {f : Nat → Joint} (b : Band f j n) (h : k≤n) : Band f j k :=
  ⟨fun x l u=>b.high x l (by omega),fun x l u=>b.atPos x l (by omega),b.low⟩

theorem interior {f : Nat → Joint} (m : Nat) (l : 1≤j) (b : j≤3+2*m)
    (band : Band f j (3+2*m)) : inside f right m 156=1 := by
  induction m with
  | zero =>
    rw [inside]
    by_cases x0 : j=3
    · rw [band.atPos (3) (by omega) (by omega),
          band.low (2) (by omega) (by omega),
          band.low (1) (by omega) (by omega)]
      decide +kernel
    by_cases x1 : j=2
    · rw [band.high (3) (by omega) (by omega),
          band.atPos (2) (by omega) (by omega),
          band.low (1) (by omega) (by omega)]
      decide +kernel
    by_cases x2 : j=1
    · rw [band.high (3) (by omega) (by omega),
          band.high (2) (by omega) (by omega),
          band.atPos (1) (by omega) (by omega)]
      decide +kernel
    omega
  | succ m ih =>
    rw [inside]
    by_cases x0 : j=(3+2*m+2)
    · rw [band.atPos (3+2*m+2) (by omega) (by omega),
          band.low (3+2*m+1) (by omega) (by omega),
          show stride cross first 156=81 by decide +kernel]
      exact close81 m fun t l h=>band.low t l (by omega)
    by_cases x1 : j=(3+2*m+1)
    · rw [band.high (3+2*m+2) (by omega) (by omega),
          band.atPos (3+2*m+1) (by omega) (by omega),
          show stride pair cross 156=88 by decide +kernel]
      exact close88 m fun t l h=>band.low t l (by omega)
    rw [band.high (3+2*m+2) (by omega) (by omega),
        band.high (3+2*m+1) (by omega) (by omega),
          show stride pair pair 156=156 by decide +kernel]
    exact ih (by omega) (band.trim (by omega))

theorem through {f : Nat → Joint} (m : Nat) (l : 1≤j) (b : j≤3+2*m+3)
    (band : Band f j (3+2*m+3)) :
    inside f right m (header m f 6)=1 := by
  unfold header
  by_cases x0 : j=(3+2*m+3)
  · rw [band.atPos (3+2*m+3) (by omega) (by omega),
        band.low (3+2*m+2) (by omega) (by omega),
        band.low (3+2*m+1) (by omega) (by omega),
      show openAt cross first first 6=108 by decide +kernel]
    exact close108 m fun t l h=>band.low t l (by omega)
  by_cases x1 : j=(3+2*m+2)
  · rw [band.high (3+2*m+3) (by omega) (by omega),
        band.atPos (3+2*m+2) (by omega) (by omega),
        band.low (3+2*m+1) (by omega) (by omega),
      show openAt pair cross first 6=81 by decide +kernel]
    exact close81 m fun t l h=>band.low t l (by omega)
  by_cases x2 : j=(3+2*m+1)
  · rw [band.high (3+2*m+3) (by omega) (by omega),
        band.high (3+2*m+2) (by omega) (by omega),
        band.atPos (3+2*m+1) (by omega) (by omega),
      show openAt pair pair cross 6=92 by decide +kernel]
    exact close92 m fun t l h=>band.low t l (by omega)
  rw [band.high (3+2*m+3) (by omega) (by omega),
      band.high (3+2*m+2) (by omega) (by omega),
      band.high (3+2*m+1) (by omega) (by omega),
      show openAt pair pair pair 6=156 by decide +kernel]
  exact interior m (by omega) (by omega) (band.trim (by omega))
#print axioms through
end CrestRead
end
end Current.Wide.Arch

