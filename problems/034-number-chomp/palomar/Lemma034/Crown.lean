module

public import Lemma034.OneTip

@[expose] public section

namespace Chomp.Spikes
open Numbers Series Fan Exchange Box
variable {S U V A B : Pool} {m N x y p q i j k z : Nat}

theorem high_after (S U : Pool) (a b : Nat) :
    High S (remove S U a) b ↔ High S U b ∧ ¬above S a b :=
  ⟨fun t => ⟨⟨⟨t.1.1.1,t.1.2⟩,t.2⟩,t.1.1.2⟩,
    fun t => ⟨⟨⟨t.1.1.1,t.2⟩,t.1.1.2⟩,t.1.2⟩⟩

theorem partition (S U : Pool) (N : Nat) :
    num N (low S U)+num N (High S U) = num N (safe U) := by
  have e : num N (low S U) = num N (fun i => safe U i ∧ Atom S i) :=
    counted fun _ _ => ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  rw [e]
  exact splitNum N (safe U) (Atom S)

def Row (S U : Pool) :=
  ∀ i j, High S U i → High S U j → above S i j → i=j

theorem Row.cut (u : Row S U) (x : Nat) : Row S (remove S U x) :=
  fun i j a b => u i j ((high_after _ _ _ _).mp a).1 ((high_after _ _ _ _).mp b).1

theorem one_layer (g : Numerical S m) (d : Down S U N) (a : Atom S x)
    (b : Over S U x) (c : Row S U) :
    Losing S U ↔ num N (low S U)%2=0 ∧ num N (High S U)%2=0 := by
  let W := peel S U x
  have q := d.peeled a.1.1 g
  have l : Flat S W := by
    intro i h
    refine ⟨⟨h.1.1,h.2⟩,?_⟩
    intro j k p r t
    by_cases y : j=0
    · exact .inl y
    have abovejk : above S j i := ⟨k,r,t⟩
    have jh : safe W j := ⟨q.pred p h.1 abovejk,y⟩
    have e := c _ _ (Fan.high a jh) (Fan.high a h) ⟨k,r,by omega⟩
    omega
  have z : num N (low S W) = num N (High S U) := by
    have eq : num N (low S W) = num N (safe W) :=
      counted (fun i _ => ⟨fun h => ⟨h.2,h.1.1.2⟩,fun h => ⟨l i h,h.1⟩⟩)
    have t := partition S U N
    have f := b.split a d
    unfold W at *
    omega
  rw [common g a d b,flat_rule g q l]
  unfold W at z
  rw [z]

end Chomp.Spikes
