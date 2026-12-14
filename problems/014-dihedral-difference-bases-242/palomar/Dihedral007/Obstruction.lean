module

public import Dihedral007.Relative

@[expose] public section

namespace DihedralSquare
open Finset

theorem reduce_eq_of_mod {p : ℕ} [NeZero p] {a b : ZMod (p*p)}
    (h : a.val % p = b.val % p) : reduce p a = reduce p b := by
  calc
    reduce p a = (a.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact map_natCast _ _
    _ = (b.val : ZMod p) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
    _ = reduce p b := by rw [← map_natCast (reduce p), ZMod.natCast_zmod_val]

theorem coset_obstruction {p : ℕ} [NeZero p] (hp : 2 < p)
    (A B : Finset (ZMod (p*p))) (hA : A.card=p) (hB : B.card=p)
    (hcov : Function.Surjective (fun x : (↥A × ↥B) => (x.1 : ZMod (p*p)) + (x.2 : ZMod (p*p))))
    (hrot : ∀ d, (∃ x∈A, ∃ y∈A, x-y=d) ∨ (∃ x∈B, ∃ y∈B, x-y=d))
    (hcos : ∀ a∈A, ∀ b∈A, a.val % p = b.val % p) : False := by
  classical
  have ha' : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := ha'
  have hq (x) (hx : x∈A) : reduce p x = reduce p a := reduce_eq_of_mod (hcos x hx a ha)
  let f (b : ↥B) : ZMod (p*p) := b.val
  have sur : Function.Surjective (fun b : ↥B => reduce p (f b)) := by
    intro z
    obtain ⟨t,ht⟩ := ZMod.castHom_surjective (dvd_mul_right p p) (reduce p a + z)
    obtain ⟨⟨x,b⟩,hh⟩ := hcov t
    use b
    have he := congrArg (reduce p) hh
    change reduce p (x.val+b.val) = reduce p t at he
    rw [map_add, hq x.val x.property, ht] at he
    exact add_left_cancel he
  have card : Fintype.card ↥B = p := (Fintype.card_coe B).trans hB
  have eqc : Fintype.card ↥B = Fintype.card (ZMod p) := by simpa only [ZMod.card] using card
  have inj := ((Fintype.bijective_iff_surjective_and_card _).2 ⟨sur,eqc⟩).1
  apply transversal_gap hp card f inj
  intro d hd
  rcases hrot d with ⟨x,hx,y,hy,he⟩ | ⟨x,hx,y,hy,he⟩
  · have hv := congrArg (reduce p) he
    rw [map_sub,hq x hx,hq y hy,sub_self,hd] at hv
    have hz := (ZMod.natCast_eq_zero_iff 1 p).1 (by simpa using hv.symm)
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hz)
  · exact ⟨⟨x,hx⟩, ⟨y,hy⟩,he⟩

end DihedralSquare
