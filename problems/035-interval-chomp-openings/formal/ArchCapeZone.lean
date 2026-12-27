import ArchCapeDefs
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace CapeRead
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

theorem close98 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f noQ m 98=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close414 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f noQ m 414=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close435 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f noQ m 435=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close946 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f noQ m 946=1 := by
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (u 1 (by omega) (by omega)) (fun j l h=>u j (by omega) h)

theorem close346 {f : Nat → Joint} (m : Nat) (u : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f noQ m 346=1 := by
  cases m with
  | zero =>
    rw [inside,u 3 (by omega) (by omega),u 2 (by omega) (by omega),u 1 (by omega) (by omega)]
    decide +kernel
  | succ m =>
    rw [inside,u (3+2*m+2) (by omega) (by omega),u (3+2*m+1) (by omega) (by omega),
      show stride first first 346=946 by decide +kernel]
    exact close946 m fun j l h=>u j l (by omega)

structure Band (f : Nat → Joint) (j n : Nat) : Prop where
  high : ∀ x, j<x → x≤n → f x=behindH
  atPos : ∀ x, x=j → x≤n → f x=dropD
  low : ∀ x, 1≤x → x<j → f x=first

theorem Band.trim {f : Nat → Joint} (b : Band f j n) (h : k≤n) : Band f j k :=
  ⟨fun x l u=>b.high x l (by omega),fun x l u=>b.atPos x l (by omega),b.low⟩

theorem interior {f : Nat → Joint} (m : Nat) (l : 1≤j) (b : j≤3+2*m)
    (band : Band f j (3+2*m)) : inside f noQ m 441=1 := by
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
          show stride dropD first 441=435 by decide +kernel]
      exact close435 m fun t l h=>band.low t l (by omega)
    by_cases x1 : j=(3+2*m+1)
    · rw [band.high (3+2*m+2) (by omega) (by omega),
          band.atPos (3+2*m+1) (by omega) (by omega),
          show stride behindH dropD 441=346 by decide +kernel]
      exact close346 m fun t l h=>band.low t l (by omega)
    rw [band.high (3+2*m+2) (by omega) (by omega),
        band.high (3+2*m+1) (by omega) (by omega),
          show stride behindH behindH 441=441 by decide +kernel]
    exact ih (by omega) (band.trim (by omega))

theorem through {f : Nat → Joint} (m : Nat) (l : 1≤j) (b : j≤3+2*m+4)
    (band : Band f j (3+2*m+4)) :
    inside f noQ m (header m f 3)=1 := by
  unfold header
  by_cases x0 : j=(3+2*m+4)
  · rw [band.atPos (3+2*m+4) (by omega) (by omega),
        band.low (3+2*m+3) (by omega) (by omega),
        band.low (3+2*m+2) (by omega) (by omega),
        band.low (3+2*m+1) (by omega) (by omega),
      show openAt dropD first first first 3=98 by decide +kernel]
    exact close98 m fun t l h=>band.low t l (by omega)
  by_cases x1 : j=(3+2*m+3)
  · rw [band.high (3+2*m+4) (by omega) (by omega),
        band.atPos (3+2*m+3) (by omega) (by omega),
        band.low (3+2*m+2) (by omega) (by omega),
        band.low (3+2*m+1) (by omega) (by omega),
      show openAt behindH dropD first first 3=414 by decide +kernel]
    exact close414 m fun t l h=>band.low t l (by omega)
  by_cases x2 : j=(3+2*m+2)
  · rw [band.high (3+2*m+4) (by omega) (by omega),
        band.high (3+2*m+3) (by omega) (by omega),
        band.atPos (3+2*m+2) (by omega) (by omega),
        band.low (3+2*m+1) (by omega) (by omega),
      show openAt behindH behindH dropD first 3=435 by decide +kernel]
    exact close435 m fun t l h=>band.low t l (by omega)
  by_cases x3 : j=(3+2*m+1)
  · rw [band.high (3+2*m+4) (by omega) (by omega),
        band.high (3+2*m+3) (by omega) (by omega),
        band.high (3+2*m+2) (by omega) (by omega),
        band.atPos (3+2*m+1) (by omega) (by omega),
      show openAt behindH behindH behindH dropD 3=346 by decide +kernel]
    exact close346 m fun t l h=>band.low t l (by omega)
  rw [band.high (3+2*m+4) (by omega) (by omega),
      band.high (3+2*m+3) (by omega) (by omega),
      band.high (3+2*m+2) (by omega) (by omega),
      band.high (3+2*m+1) (by omega) (by omega),
      show openAt behindH behindH behindH behindH 3=441 by decide +kernel]
  exact interior m (by omega) (by omega) (band.trim (by omega))
#print axioms through
end CapeRead
end
end Current.Wide.Arch

