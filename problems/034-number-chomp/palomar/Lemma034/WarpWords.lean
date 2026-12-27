module

public import Lemma034.WarpStart

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
namespace Spells

theorem zero (S : Script D) (F : Lamp) : Spells S 0 0 F 0 :=
  ⟨[],[],0,0,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem promote (a : Spells S x n F I) (e : n≤m) : Spells S x m F I := by
  obtain ⟨v,w,g,d,b,c,l,r,s,z,i⟩ := a
  exact ⟨v,w,g,d,b,c,by omega,by omega,by omega,z,i⟩

theorem append (a : Spells S x n F I) (b : Spells S y m F O) :
    Spells S (x+y) (n+m) F (I+O) := by
  obtain ⟨v,w,g,d,b₁,c,l,r,s,z,i⟩ := a
  obtain ⟨v',w',g',d',b₂,c',l',r',s',z',i'⟩ := b
  refine ⟨v++v',w++w',g+g',d+d',?_,?_,?_,by omega,by omega,?_,?_⟩
  · exact fun k t => (List.mem_append.mp t).elim (b₁ k) (b₂ k)
  · exact fun k t => (List.mem_append.mp t).elim (c k) (c' k)
  · simp only [List.length_append];omega
  · simp only [List.map_append,List.sum_append,Int.add_mul];omega
  · simp only [List.map_append,List.sum_append];omega

theorem remove (a : Spells S x n F I) (b : Spells S y m F O) (le : y≤x) :
    Spells S (x-y) (n+m) F (I-O) := by
  obtain ⟨v,w,g,d,b₁,c,l,r,s,z,i⟩ := a
  obtain ⟨v',w',g',d',b₂,c',l',r',s',z',i'⟩ := b
  refine ⟨v++w',w++v',g-g',d-d',?_,?_,?_,by omega,by omega,?_,?_⟩
  · exact fun k t => (List.mem_append.mp t).elim (b₁ k) (c' k)
  · exact fun k t => (List.mem_append.mp t).elim (c k) (b₂ k)
  · simp only [List.length_append];omega
  · simp only [List.map_append,List.sum_append,Int.sub_mul];omega
  · simp only [List.map_append,List.sum_append];omega

theorem layer (S : Script D) (F : Lamp) (i : Nat) :
    Spells S (i*radix D) 0 F 0 :=
  ⟨[],[],i,0,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem single {k : Key} (S : Script D) (F : Lamp) (i : Nat)
    (u : D.useful k) (d' : d≤18) :
    Spells S (i*radix D+1024*S.val k+d) 1 F (F k) :=
  ⟨[k],[],i,d,by simpa using u,by simp,by simp,by omega,by omega,by simp,by simp⟩

end Spells
end Chomp.Loom
