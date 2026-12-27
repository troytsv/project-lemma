import AtlasLaw
namespace Interval.Atlas
open JournalSix

/-- The largest minimum winning opening over the offsets classified at size a.
    Use zero when there are no wins. -/
def firstCap (a : Nat) : Nat :=
  if a%2=0 then if 22≤a then 16*a-26 else 0
  else if 37≤a then 15*a-22 else if 21≤a then 11*a-8 else if 3≤a then a else 0

/-- The corresponding maximum over every winning opening. -/
def lastCap (a : Nat) : Nat :=
  if a%2=0 then if 22≤a then 16*a-26 else 0
  else if 37≤a then 15*a-16 else if 21≤a then 11*a-8 else if 3≤a then 2*a-1 else 0

def enough (a b : Nat) := ∀ c : Nat, 0<c → c<a → 4*c≤a+3 →
  Wins a c .A (S a c) → ∃ x, x≤b ∧ opening a c x

def covers (a b : Nat) := ∀ c : Nat, 0<c → c<a → 4*c≤a+3 →
  ∀ x, opening a c x → x≤b

theorem bounded (law : classification) (a:Nat) : enough a (firstCap a) ∧ covers a (lastCap a) := by
  constructor
  · intro c h l r f
    have w := (resultOfList h l (law a c h l r)).mp f
    suffices ∃ x, x≤firstCap a ∧ forecast a c x by
      obtain ⟨x,b,e⟩ := this
      exact ⟨x,b,(law a c h l r x).mpr e⟩
    unfold firstCap forecast
    rcases w with t|t|t|t
    · exact ⟨a,by repeat' first | split | omega⟩
    · by_cases e : a%2=0
      · exact ⟨16*a-26,by repeat' first | split | omega⟩
      exact ⟨11*a-8,by repeat' first | split | omega⟩
    · exact ⟨15*a-4*c-1,by repeat' first | split | omega⟩
    by_cases e : a%2=0
    · exact ⟨15*a-4*c-1,by repeat' first | split | omega⟩
    exact ⟨15*a-2*c-2,by repeat' first | split | omega⟩
  intro c h l r x e
  have w := (law a c h l r x).mp e
  unfold forecast at w
  unfold lastCap
  repeat' first | split | omega

/-- In every nonempty case a single offset attains both extrema. -/
theorem extremal (law : classification) (a:Nat) (nontrivial : 0<firstCap a ∨ 0<lastCap a) :
    ∃ c, 0<c ∧ c<a ∧ 4*c≤a+3 ∧ opening a c (firstCap a) ∧ opening a c (lastCap a) ∧
      ∀ x, opening a c x → firstCap a ≤ x := by
  have use (c:Nat) (h:0<c) (l:c<a) (r:4*c≤a+3)
      (z:forecast a c (firstCap a) ∧ forecast a c (lastCap a) ∧ ∀ x, forecast a c x → firstCap a≤x) :
      0<c ∧ c<a ∧ 4*c≤a+3 ∧ opening a c (firstCap a) ∧ opening a c (lastCap a) ∧
        ∀ x, opening a c x → firstCap a≤x :=
    ⟨h,l,r,(law _ _ h l r _).mpr z.1,(law _ _ h l r _).mpr z.2.1,
      fun x t => z.2.2 x ((law _ _ h l r x).mp t)⟩
  unfold firstCap lastCap at nontrivial
  by_cases e:a%2=0
  · have p:22≤a := by rw [ite_eq_left e,ite_eq_left e] at nontrivial; split at nontrivial <;> omega
    refine ⟨6,use 6 (by decide) (by omega) (by omega) ?_⟩
    clear nontrivial
    simp only [firstCap,lastCap,ite_eq_left e,ite_eq_left p,forecast,true_and]
    refine ⟨by omega,by omega,?_⟩; intro x w;omega
  by_cases f:37≤a
  · refine ⟨10,use 10 (by decide) (by omega) (by omega) ?_⟩
    clear nontrivial
    simp only [firstCap,lastCap,ite_eq_right e,ite_eq_left f,forecast,true_and]
    refine ⟨by omega,by omega,?_⟩; intro x w;omega
  by_cases g:21≤a
  · refine ⟨6,use 6 (by decide) (by omega) (by omega) ?_⟩
    clear nontrivial
    simp only [firstCap,lastCap,ite_eq_right e,ite_eq_right f,ite_eq_left g,forecast,true_and]
    refine ⟨by omega,by omega,?_⟩; intro x w;omega
  have i : 3≤a := by
    simp only [ite_eq_right e,ite_eq_right f,ite_eq_right g] at nontrivial
    split at nontrivial <;> omega
  refine ⟨1,use 1 (by decide) (by omega) (by omega) ?_⟩
  clear nontrivial
  simp only [firstCap,lastCap,ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_left i,forecast,true_and]
  refine ⟨by omega,by omega,?_⟩; intro x w;omega

theorem caps (law : classification) (a b : Nat) :
    (enough a b ↔ firstCap a ≤ b) ∧ (covers a b ↔ lastCap a ≤ b) := by
  have good := bounded law a
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro L
    by_cases q : 0<firstCap a
    · obtain ⟨c,h,l,r,⟨u,v,w⟩,_,e⟩ := extremal law a (.inl q)
      obtain ⟨x,z,d⟩ := L c h l r (.choose _ u v w)
      exact Nat.le_trans (e x d) z
    omega
  · intro p c h l r F
    obtain ⟨x,y,z⟩ := good.1 c h l r F
    exact ⟨x,Nat.le_trans y p,z⟩
  · intro L
    by_cases q : 0<lastCap a
    · obtain ⟨c,h,l,r,_,z,_⟩ := extremal law a (.inr q)
      exact L c h l r _ z
    omega
  intro p c h l r x w
  exact Nat.le_trans (good.2 c h l r x w) p

theorem uniform (law : classification) {a c x : Nat} (h:0<c) (l:c<a) (r:4*c≤a+3)
    (u:opening a c x) : x+26≤16*a ∧ (x+26=16*a ↔ c=6 ∧ a%2=0) := by
  have w := (law a c h l r x).mp u
  unfold forecast at w
  omega

#print axioms caps
#print axioms uniform
end Interval.Atlas
