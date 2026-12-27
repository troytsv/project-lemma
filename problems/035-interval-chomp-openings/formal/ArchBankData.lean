import ArchRelayTest
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Bank
open Profile CapeRead Relay Cape
set_option maxHeartbeats 1800000
structure Signal where
  st : Nat
  bit : Bool
  seen : Bool
  deriving DecidableEq
abbrev Run := Nat → Bool → Bool → Nat

def l0 : List Signal := [⟨3,false,false⟩,⟨10,true,true⟩,⟨11,true,true⟩,⟨12,false,true⟩,⟨18,false,true⟩]
def l1 : List Signal := [⟨6,false,false⟩,⟨7,true,true⟩,⟨14,true,true⟩,⟨15,false,true⟩,⟨16,false,true⟩]
def l2 : List Signal := [⟨12,false,false⟩,⟨15,true,true⟩,⟨31,true,true⟩,⟨34,false,true⟩,⟨39,false,true⟩]
def l3 : List Signal := [⟨36,false,false⟩,⟨37,true,false⟩,⟨39,true,true⟩,⟨40,false,true⟩,⟨53,false,true⟩,⟨55,false,true⟩,⟨56,true,true⟩,⟨93,true,true⟩]
def l4 : List Signal := [⟨111,true,true⟩,⟨112,false,true⟩,⟨116,false,true⟩,⟨117,true,true⟩,⟨124,false,true⟩,⟨125,true,true⟩,⟨126,false,true⟩,⟨127,true,true⟩,⟨128,false,true⟩,⟨183,true,true⟩]
def l5 : List Signal := [⟨273,true,true⟩,⟨274,false,true⟩,⟨276,false,true⟩,⟨277,true,true⟩,⟨284,false,true⟩,⟨290,false,true⟩,⟨291,false,true⟩,⟨292,true,true⟩,⟨293,true,true⟩,⟨294,true,true⟩,⟨295,false,true⟩,⟨296,false,true⟩,⟨297,true,true⟩,⟨306,false,true⟩,⟨308,true,true⟩,⟨309,true,true⟩,⟨790,true,true⟩,⟨804,false,true⟩,⟨811,false,true⟩,⟨862,true,true⟩,⟨863,false,true⟩,⟨869,true,true⟩]
def l6 : List Signal := [⟨358,false,true⟩,⟨362,false,true⟩,⟨363,true,true⟩,⟨371,true,true⟩,⟨372,false,true⟩,⟨373,true,true⟩,⟨374,false,true⟩,⟨425,true,true⟩,⟨463,true,true⟩,⟨473,true,true⟩,⟨476,false,true⟩,⟨502,false,true⟩,⟨506,false,true⟩,⟨524,true,true⟩,⟨525,false,true⟩,⟨527,true,true⟩,⟨529,false,true⟩,⟨530,true,true⟩,⟨531,false,true⟩,⟨538,false,true⟩,⟨1169,true,true⟩,⟨1172,false,true⟩,⟨1178,false,true⟩]
def l7 : List Signal := [⟨218,true,true⟩,⟨219,false,true⟩,⟨221,true,true⟩,⟨223,false,true⟩,⟨224,true,true⟩,⟨229,false,true⟩,⟨230,true,true⟩,⟨231,false,true⟩,⟨293,false,true⟩,⟨295,false,true⟩,⟨304,true,true⟩]
def l8 : List Signal := [⟨99,true,true⟩,⟨146,true,true⟩,⟨147,false,true⟩,⟨158,false,true⟩]

def four (a b c d : Nat) (t : Nat) (x y : Bool) :=
  hop d true (hop c y (hop b true (hop a x t)))
def a1 : Run := fun t x _=>hop A2 true (hop A1 x (hop A0 true t))
def a2 : Run := fun t x _=>hop A4 true (hop A3 x t)
def a3 : Run := fun t x _=>hop A8 false (hop A7 false (hop A6 true (hop A5 x (hop A0 false t))))
def a4 : Run := four A9 A10 A11 A12
def a5 : Run := four A13 A14 A15 A16
def a6 : Run := four A17 A18 A19 A20
def a7 : Run := fun t=>four A22 A23 A24 A25 (hop A21 true t)
def a8 : Run := four A26 A27 A28 A29
def a9 : Run := fun t=>four A30 A31 A32 A33 (hop A21 false t)
def a10 : Run := four A34 A35 A36 A37
def output (t : Signal) (y : Bool) :=
  hop A44 false (hop A43 true (hop A42 true (four A38 A39 A40 A41 t.st true y)))
def fire (f : Run) (t : Signal) (x y : Bool) : Signal := ⟨f t.st x y,(t.bit ^^ x) ^^ y,t.seen || x⟩
def Test (f : Run) (p q : List Signal) (h g : Bool) :=
  ∀ t, t ∈ p → ∀ x y, (h=true → y=false) → (g=true → (t.seen || x)=true) → fire f t x y ∈ q
def B := [false,true]
theorem bothB (x : Bool) : x ∈ B := by cases x <;> simp [B]
def check (f : Run) (p q : List Signal) (h g : Bool) :=
  p.all fun t=>B.all fun x=>B.all fun y=>(h && y) || (g && !(t.seen || x)) || q.contains (fire f t x y)
theorem tested {f : Run} {p q : List Signal} {h g : Bool} (e : check f p q h g=true) : Test f p q h g := by
  intro t m x y v w
  have z:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ m) _ (bothB x)) _ (bothB y)
  have d:(h && y)=false := by cases h <;>simp_all
  have u:(g && !(t.seen || x))=false := by cases g; rfl;rw [w rfl];rfl
  apply List.contains_iff_mem.mp
  simpa only [d,u,Bool.false_or] using z
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem b1 : Test a1 l0 l1 true false := tested (by decide +kernel)
theorem b2 : Test a2 l1 l0 true false := tested (by decide +kernel)
theorem b3 : Test a3 l0 l2 true false := tested (by decide +kernel)
theorem b4 : Test a4 l2 l3 false false := tested (by decide +kernel)
theorem b5 : Test a5 l3 l4 false true := tested (by decide +kernel)
theorem b6 : Test a6 l4 l5 false false := tested (by decide +kernel)
theorem b7 : Test a7 l5 l6 false false := tested (by decide +kernel)
theorem b8 : Test a8 l6 l5 false false := tested (by decide +kernel)
theorem b9 : Test a9 l5 l7 false false := tested (by decide +kernel)
theorem b10 : Test a10 l7 l8 false false := tested (by decide +kernel)
theorem fin (t : Signal) (e : t∈l8) (y : Bool) : output t y=(t.bit ^^ y).toNat := by
  have v:l8.all (fun z=>B.all fun b=>output z b==(z.bit ^^ b).toNat)=true:=by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp v _ e) _ (bothB y))
#print axioms b7
#print axioms fin
end Bank
end
end Current.Wide.Arch

