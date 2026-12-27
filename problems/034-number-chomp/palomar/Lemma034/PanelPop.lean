module

public import Lemma034.PanelRecord

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

def tick (S : Pool) (m : Nat) (H : Pool) (y : Nat) : Pool :=
  fun i => H i ∨ (i=y ∧ above S m y)

theorem dec (_q : Down S U N) (y : Nat) :
    num N (special S m (remove S U y)) ≤ num N (special S m U) := by
  apply Box.inject (fun i j => i=j)
  · exact fun i h v => ⟨i,h,v.was,rfl⟩
  intro j _ _ i _ _ a k _ _ b
  exact a.trans b.symm

theorem dec_one (g : Numerical S m) (q : Down S U N) (r : Row S U)
    (a : special S m U y) :
    num N (special S m (remove S U y))+1=num N (special S m U) := by
  symm
  apply take_one (q.bd a.1.1.1) a
  intro i _
  rw [special,upper_minus g r a.1]
  exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩

theorem tick_limit (S : Pool) (m N : Nat) (H : Pool) (y : Nat) :
    num N (tick S m H y) ≤ num N H+1 := by
  apply Nat.le_trans _ (tag_le H y N)
  apply Box.inject (fun i j => i=j)
  · exact fun i h v => ⟨i,h,v.elim (fun w => Or.inr w) (fun w => Or.inl w.1),rfl⟩
  intro j _ _ i _ _ a k _ _ b
  exact a.trans b.symm

theorem tick_same (a : special S m U y) (H : Pool) : tick S m H y=H := by
  funext i
  exact propext ⟨fun v => v.elim id fun b => False.elim (a.2 b.2),Or.inl⟩

namespace Record
variable (w : Record S m N x l H U)
include w

theorem pop (g : Numerical S m) (r : Row S U) (a : High S U y) :
    Record S m N x l (tick S m H y) (remove S U y) := by
  refine ⟨w.label,w.valid.cut g _,w.moves,?_,?_⟩
  · intro i b
    have lo := lower_unchanged g w.valid a
    exact ((and_iff_right b).symm).trans (by
      change low S (remove S U y) i ↔ _
      rw [lo,low,and_iff_right b,w.lows _ b])
  intro i
  constructor
  · intro t
    have u := (upper_minus g r a i).mp t.1
    obtain ⟨e,b,d,f⟩ := (w.highs i).mp ⟨u.1,t.2⟩
    exact ⟨e,b,d,fun q => q.elim f (fun h => u.2 h.1)⟩
  rintro ⟨e,b,d,f⟩
  have v := (w.highs i).mpr ⟨e,b,d,fun h => f (.inl h)⟩
  have ne : i≠y := fun eq => f (.inr ⟨eq,eq ▸ v.2⟩)
  exact ⟨(upper_minus g r a i).mpr ⟨v.1,ne⟩,v.2⟩

theorem match_panel (v : Panels S m N D R) (u : Robust S m N t D)
    (a : l.length≤3) (z : num N H≤t+1) (b : Bool) :
    ∃ p, D b p ∧ low S U p ∧ num N (High S (remove S U p))%2=0 := by
  obtain ⟨p,d,h,n,c⟩ := u x w.label l w.moves a H z b (num N (side S m U R b)%2) (by omega)
  have am := (v.valid _ _ d).1
  refine ⟨p,d,⟨am,(w.lows _ am).mpr ⟨h,n⟩⟩,?_⟩
  have special_count := counted (N:=N) (fun i _ => v.hit d w.valid i)
  have spill_count : num N (spill S m (remove S U p))=num N (rest S m x l H p) := by
    apply counted
    intro i _
    rw [rest,← w.highs i,spill,high_after]
    exact ⟨fun b => ⟨⟨b.1.1,b.2⟩,b.1.2⟩,fun b => ⟨⟨b.1.1,b.2⟩,b.1.2⟩⟩
  have := split_high S (remove S U p) m N
  omega

end Record

end Chomp.Fence
