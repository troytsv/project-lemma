module

public import Lemma034.WarpWords

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
private theorem coarse {a b v r s : Int}
    (g : 0<v) (h : a*v+r=b*v+s) (u : r<s+v) (t : s<r+v) :
    a=b := by
  rcases Int.lt_trichotomy a b with e|e|e
  · have := Int.mul_le_mul_of_nonneg_right (show a+1≤b by omega) (Int.le_of_lt g)
    rw [Int.add_mul,Int.one_mul] at this
    omega
  · exact e
  have := Int.mul_le_mul_of_nonneg_right (show b+1≤a by omega) (Int.le_of_lt g)
  rw [Int.add_mul,Int.one_mul] at this
  omega

namespace Spells
theorem near (a : Spells S x n F I) (b : Spells S y m F O)
    (h : n+m≤24) (e : x<y+19) (u : y<x+19) : I=O := by
  obtain ⟨v,w,g,d,b₁,c,l,r,s,z,i⟩ := a
  obtain ⟨v',w',g',d',b₂,c',l',r',s',z',i'⟩ := b
  have len₁ : (v++w').length≤24 := by rw [List.length_append];omega
  have len₂ : (v'++w).length≤24 := by rw [List.length_append];omega
  have sel₁ : ∀ k∈v++w', D.useful k := fun k t =>
    (List.mem_append.mp t).elim (b₁ k) (c' k)
  have sel₂ : ∀ k∈v'++w, D.useful k := fun k t =>
    (List.mem_append.mp t).elim (b₂ k) (c k)
  have d1 := Nat.le_trans (S.sumCap sel₁) (Nat.mul_le_mul_right _ len₁)
  have d2 := Nat.le_trans (S.sumCap sel₂) (Nat.mul_le_mul_right _ len₂)
  simp only [List.map_append,List.sum_append] at d1 d2
  have sep : radix D=65536*(cost D.slots+1) := rfl
  have eq := coarse (a:=g) (b:=g') (v:=radix D)
    (r:=(y:Int)-g*radix D) (s:=(y:Int)-g'*radix D)
    (by omega) (by omega) (by omega) (by omega)
  subst g'
  have ep : ((v++w').map S.val).sum=((v'++w).map S.val).sum := by
    simp only [List.map_append,List.sum_append]
    omega
  have val := S.free len₁ len₂ sel₁ sel₂ ep F
  simp only [List.map_append,List.sum_append] at val
  omega

end Spells

namespace Script

noncomputable def read (S : Script D) (F : Lamp) (x : Nat) : Int := by
  classical
  exact if a : ∃ v, Spells S x 6 F v then Classical.choose a else 0

theorem correct (w : Spells S x n F I) (t : n≤6) : S.read F x=I := by
  have a : ∃ v, Spells S x 6 F v := ⟨I,w.promote t⟩
  rw [read,dite_eq_left a]
  exact (Classical.choose_spec a).near w (by omega) (by omega) (by omega)

theorem mark (w : Spells S x n F I) (t : n≤6) : Spells S x n F (S.read F x) := by
  rw [correct w t];exact w
end Script
end Chomp.Loom
