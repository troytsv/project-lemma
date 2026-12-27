import RegionCount

namespace Interval
noncomputable section

/-- Ignore moves that cannot win. Of the remaining points each layer
    is an antichain. If the top is nonempty, one bottom point clears it.
    The other bottom points may have arbitrary neighbourhoods. -/
structure Clearing (a c : Nat) (J I : Mark) (L U : Board) (b : Nat) : Prop where
  limit : ∀ x, L x ∨ U x → x<b
  lone : ∀ x y, (L x ∧ L y) ∨ (U x ∧ U y) → D a c x y → x=y
  up : ∀ x y, U x → L y → ¬D a c x y
  live : ∀ P, I P → ¬J P
  allow : ∀ P, I P → ∀ x, goodAt a c J P x → L x ∨ U x
  keep : ∀ P, I P → ∀ x, L x ∨ U x → P x → I (cut a c P x)
  cover : ∀ P, I P → ∀ y, U y → P y → ∃ x, L x ∧ P x ∧ ∀ z, U z → D a c x z

variable {a c b x : Nat} {I J : Mark} {L U P Q : Board}

def tally (b : Nat) (L P : Board) := pop (fun z => L z ∧ P z) 0 b

theorem tally.atPoint (e : tally b L P ≠ 0) : ∃ x, L x ∧ P x := by
  obtain ⟨x,_,_,t⟩ := popPoint e
  exact ⟨x,t⟩

theorem tally.take (l : x<b) (u : L x) (p : P x)
    (s : ∀ y, L y → D a c x y → x=y) :
    tally b L (cut a c P x)+1=tally b L P := by
  apply popDrop (Nat.zero_le _) l ⟨u,p⟩
  intro z _ _
  exact ⟨fun ⟨v,h,f⟩ => ⟨⟨v,h⟩,fun g => f (.inl g.symm)⟩,
    fun ⟨⟨v,h⟩,f⟩ => ⟨v,h,fun d => f (s z v d).symm⟩⟩

theorem Clearing.reduce (g : Clearing a c J I L U b) (h : I P)
    (t : tally b U P ≠ 0) :
    ∃ x, P x ∧ I (cut a c P x) ∧ tally b L (cut a c P x)=tally b L P ∧
      tally b U (cut a c P x)+1=tally b U P := by
  obtain ⟨x,v,p⟩ := tally.atPoint t
  refine ⟨x,p,g.keep P h _ (.inr v) p,?_,tally.take (g.limit _ (.inr v)) v p
    (fun z u => g.lone x z (.inr ⟨v,u⟩))⟩
  apply popEq
  intro z _ _
  exact and_congr_right fun w => and_iff_left (g.up x z v w)

theorem Clearing.erase (g : Clearing a c J I L U b) (h : I P)
    (t : tally b L P ≠ 0) :
    ∃ x, P x ∧ I (cut a c P x) ∧ tally b L (cut a c P x)+1=tally b L P ∧
      tally b U (cut a c P x)=0 := by
  have ex : ∃ x, L x ∧ P x ∧ ∀ z, U z → P z → D a c x z := by
    by_cases q : ∃ y, U y ∧ P y
    · obtain ⟨y,u,p⟩ := q
      obtain ⟨x,l,v,f⟩ := g.cover _ h y u p
      exact ⟨x,l,v,fun z w _ => f z w⟩
    obtain ⟨x,u,p⟩ := tally.atPoint t
    exact ⟨x,u,p,fun z w v => False.elim (q ⟨z,w,v⟩)⟩
  obtain ⟨x,v,p,f⟩ := ex
  refine ⟨x,p,g.keep P h _ (.inl v) p,tally.take (g.limit _ (.inl v)) v p
    (fun z u => g.lone x z (.inl ⟨v,u⟩)),?_⟩
  exact pop0 fun z _ _ w => w.2.2 (f z w.1 w.2.1)

theorem Clearing.loss (g : Clearing a c J I L U b) (h : I P) (fin : bounded P) :
    Loss a c J P ↔ tally b L P%2=0 ∧ tally b U P%2=0 := by
  obtain ⟨n,hb⟩ := fin
  induction e : count P n using Nat.strongRecOn generalizing P with
  | ind k ih =>
    have step (x) (p : P x) (u : I (cut a c P x)) :
        Loss a c J (cut a c P x) ↔
          tally b L (cut a c P x)%2=0 ∧ tally b U (cut a c P x)%2=0 :=
      ih _ (e ▸ dropSize a c p n (hb x p)) u (fun z t => hb _ t.1) rfl
    rw [recursion]
    constructor
    · rintro ⟨_,f⟩
      have l : tally b L P%2=0 := by
        by_cases v : tally b L P%2=0
        · exact v
        obtain ⟨x,p,u,w,z⟩ := g.erase h (by omega)
        exact False.elim (f ⟨x,p,(step x p u).mpr (by omega)⟩)
      refine ⟨l,?_⟩
      by_cases v : tally b U P%2=0
      · exact v
      obtain ⟨x,p,u,w,z⟩ := g.reduce h (by omega)
      exact False.elim (f ⟨x,p,(step x p u).mpr (by omega)⟩)
    rintro ⟨l,u⟩
    refine ⟨g.live _ h,?_⟩
    rintro ⟨x,p,v⟩
    have f := g.allow _ h x ⟨p,v⟩
    have d := (step x p (g.keep _ h x f p)).mp v
    have lim := g.limit _ f
    rcases f with m|m
    · have := tally.take (a:=a) (c:=c) lim m p (fun y t => g.lone x y (.inl ⟨m,t⟩))
      omega
    have := tally.take (a:=a) (c:=c) lim m p (fun y t => g.lone x y (.inr ⟨m,t⟩))
    omega

#print axioms Clearing.loss
end
end Interval
