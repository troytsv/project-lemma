module

public import Lemma034.GardenLaw

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
variable {X M : Pool} {f : Nat → Nat}
def Solo (S X C : Pool) (N a : Nat) :=
  X a ∧ num N (remove S C a)%2=1 ∧ ∀ i, X i → num N (remove S C i)%2=1 → i=a

def Gate (S V X C M : Pool) (N a : Nat) :=
  Solo S X C N a ∧ ∃ i, M i ∧ Spare S V i

theorem Deck.optional (d : Deck S V W C D X M N f) (g : Numerical S m)
    (z : Solo S X C N a) : Losing S V ↔ ¬Losing S (remove S V a) := by
  have v : live V X a := d.initial.symm ▸ z.1
  have y := d.see v
  have e := d.law g (d.push g d.base z.1 z.2.1)
  have t := d.start g
  rw [d.read g y.1.1,d.initial] at e
  rw [t,cold_rule,e]
  exact ⟨fun h b => h ⟨a,d.frame.d.bd v.2,z.1,z.2.1,b⟩,
    fun h ⟨i,_,q,r,b⟩ => h (z.2.2 _ q r ▸ b)⟩

theorem Deck.one (d : Deck S V W C D X M N f) (g : Numerical S m)
    (z : Solo S X C N a) (p : M i) (sp : Spare S V i)
    (h : ¬Losing S V) : Losing S (remove S V i) := by
  have w : Losing S (remove S V a) :=
    Classical.byContradiction fun e => h ((d.optional g z).mpr e)
  have k := d.frame.d
  have u := d.frame.keep g sp
  apply (u.d.play g).mpr
  rintro ⟨y,b,c⟩
  rcases d.sift g u (fun _ t => t.1) d.first b c with ⟨v,t⟩ | ⟨_,f'⟩
  · obtain rfl := z.2.2 _ v.1 t
    rw [exchange_moves] at c
    have ix : i≠y := fun e => b.1.2 (e ▸ refl g i)
    have q := sp.stays g k ⟨b.1.1,b.2⟩ (Ne.symm ix)
    exact losing_excludes w i ⟨q.1.2,q.1.1.1.2⟩ c
  have cold' : Losing S (Cut S V i (f i)) :=
    Fence.swap g u.d f' (d.once g d.base p sp) c
  have r := (d.law g (d.twice g d.base p sp)).mp cold'
  rw [d.quiet g p,d.initial] at r
  exact h ((d.start g).mpr r)

theorem Deck.bits (d : Deck S V W C D X M N f) (g : Numerical S m)
    (z : Gate S V X C M N a) : Losing S V ∨ ∃ i, Spare S V i ∧ Losing S (remove S V i) := by
  by_cases h : Losing S V
  · exact .inl h
  obtain ⟨solo,i,p,q⟩ := z
  exact .inr ⟨i,q,d.one g solo p q h⟩

theorem lift {T R : Bool → Pool} (n : Net S m N T R) (e : Exposed S m N)
    (d : Deck S (apery S m) W C D X M N f) (z : Gate S (apery S m) X C M N a) :
    (∃ x, starts S x) ↔ cold S N X C := by
  have g := n.rail.g
  have t : Tail S N := fun i h => (positive g g.basic (n.rail.early i (by omega))).1
  rw [n.complete e (d.bits g z),opening g t,Win,and_iff_right g.basic,d.start g]

end Chomp.Garden
