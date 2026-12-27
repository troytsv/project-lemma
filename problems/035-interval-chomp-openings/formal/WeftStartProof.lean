import WeftStartGate
namespace Interval.Rotor.Weft
variable {A : Matrix} {a k i : Nat}
namespace Gate
variable {family:Nat→Matrix}

theorem bounded (ha:Size a) (rule:WordRule (model a) a (label family a))
    (labels:∀ k,Range k a → Opens (family k) k)
    {x:Nat} (early:x<ordinary a+2*a) (legal:Physical.Board a 6 x) :
    JournalSix.opening a 6 x ↔ x=ordinary a := by
  obtain ⟨q,r,h,rfl⟩:=coords (fits ha) x
  obtain ⟨l,e⟩:=(square (q:=q) (fits ha) h).mp legal
  have u:q≤(model a).last:=by
    change q≤if a<28 then 16 else 17
    unfold ordinary at early
    have :=ha.2.2
    split
    · apply Nat.le_of_not_gt
      intro w
      have :=Nat.mul_le_mul_right a (show 17≤q by omega);omega
    apply Nat.le_of_not_gt
    intro w
    have :=Nat.mul_le_mul_right a (show 18≤q by omega);omega
  have late:q=(model a).last → r+(model a).delay≤a:=by change _ → r+1≤a;omega
  change JournalSix.opening a (model a).c _ ↔ _
  change Physical.Board a (model a).c (q*a+r) at legal
  rw [physicalOpen (fits ha).region,goodAt,and_iff_right legal,loss_iff (fits ha) rule
      (Start.good_word (fits ha) h l u e late) (Start.whole_word (fits ha) h)]
  exact labels q ⟨ha,l,u⟩ a ⟨ha,l,u⟩ r h e

theorem opening (ha:Size a) (rule:WordRule (model a) a (label family a))
    (labels:∀ k,Range k a → Opens (family k) k) (x:Nat) :
    JournalSix.opening a 6 x ↔ x=16*a-26 := by
  have h:Region a 6:=(fits ha).region
  have :=ha.1
  have g:Physical.Board a 6 (ordinary a):=by
    unfold Physical.Board ordinary
    rw [←Physical.monoid h.2.1,member h];omega
  have win:JournalSix.opening a 6 (ordinary a):=
    (bounded ha rule labels (by omega) g).mpr rfl
  change JournalSix.opening a 6 x ↔ x=ordinary a
  refine ⟨fun p=>?_,fun r=>r.symm ▸ win⟩
  have low:x<ordinary a+2*a:=by
    apply Nat.lt_of_not_ge;intro b
    exact clash h win (by omega) (.inr (.inr b)) p
  exact (bounded ha rule labels low ((physicalOpen h).mp p).1).mp p

#print axioms bounded
#print axioms opening
end Gate
end Interval.Rotor.Weft
