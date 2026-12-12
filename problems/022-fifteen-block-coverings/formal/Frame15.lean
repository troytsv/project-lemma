import Weight15

open Finset
namespace Stars15.Inverse

def old (z : Model) : Edge := univ.filter fun x => 0 < deg z.F x

structure Frame (z : Model) : Prop where
  nine : z.F.card = 9
  twelve : (old z).card = 12
  three : ∀ x ∈ old z, deg z.F x = 3
  five : ∀ p ∈ z.F, z.w p = 5
  linear : ∀ p ∈ z.F, ∀ q ∈ z.s, p ≠ q → (p ∩ q).card = 1
  high : ∀ q ∈ z.G, q.card = 5
  total : ∑ q ∈ z.G, z.w q = 36
  positive : ∀ q ∈ z.s, 0 < z.w q
  tight : ∀ x, load z.s z.w x = 24

def Rigidity : Prop := ∀ z : Model, (∀ q ∈ z.s, 0 < z.w q) → Frame z
end Stars15.Inverse
