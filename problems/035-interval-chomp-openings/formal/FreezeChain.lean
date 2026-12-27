import Freeze
namespace Interval
variable {a c b t : Nat} {P Q U V : Board} {J K L : Mark}

theorem Front.freeze (f : Front a c P (b+t) Q)
    (n : ∀ j, a≤j → U j) (w : a≤t) : Frozen a c P b U Q := by
  refine ⟨⟨f.1,fun _ l v=>f.2.1 _ (by omega) v,f.2.2⟩,?_⟩
  intro x v u
  apply f.2.1 _ _ v
  apply Nat.lt_of_not_ge
  intro h
  exact u ⟨x-b,n _ (by omega),by omega⟩

theorem Frozen.next (f : Frozen a c P (b+t) V Q)
    (p : ∀ j, U j → P (b+j)) : Frozen a c U t V (slide b U Q) := by
  refine ⟨⟨fun _ h=>h.1,fun _ l u=>⟨u,f.1.2.1 _ (by omega) (p _ u)⟩,?_⟩,?_⟩
  · intro y u x v d
    exact ⟨v,f.1.2.2 _ u.2 _ (p _ v) (by unfold D at *; omega)⟩
  intro i u g
  refine ⟨u,f.2 _ (p _ u) ?_⟩
  rintro ⟨j,v,e⟩
  exact g ⟨j,v,by omega⟩

theorem slide_slide (Q V : Board) (v : ∀ j, U (t+j)) :
    slide t V (slide b U Q) = slide (b+t) V Q := by
  funext i; apply propext
  unfold slide; simp only [v,true_and,Nat.add_assoc]

theorem Local.under (g : Local a c J P b U K) (n : ∀ j, a≤j → U j)
    (w : a≤t) (f : Front a c P (b+t) Q) :
    (J Q ∨ ∃ x, x<b+t ∧ goodAt a c J Q x) ↔
    (K (slide b U Q) ∨ ∃ x, x<t ∧ goodAt a c K (slide b U Q) x) := by
  have u := f.freeze n w
  by_cases h : K (slide b U Q)
  · refine iff_of_true ?_ (.inl h)
    rcases (g.below _ u).mpr h with v|⟨x,l,e⟩
    · exact .inl v
    exact .inr ⟨x,by omega,e⟩
  have j : ¬J Q := fun v=>h ((g.below _ u).mp (.inl v))
  have m (x : Nat) := (g.gate n).moves (x:=x) u h
  simp only [m,or_iff_right j,or_iff_right h]
  constructor
  · rintro ⟨x,l,i,e,z⟩; exact ⟨i,by omega,z⟩
  rintro ⟨i,l,z⟩; exact ⟨b+i,by omega,i,rfl,z⟩

theorem Local.link (g : Local a c J P b U K) (n : ∀ j, a≤j → U j)
    (p : ∀ j, U j → P (b+j)) (w : a≤t) (h : Local a c K U t V L) :
    Local a c J P (b+t) V L := by
  constructor
  · intro Q f
    rw [g.under n w f.1,h.below _ (f.next p),slide_slide Q V (fun _=>n _ (by omega))]
  intro Q f i v e
  rw [g.under n w (f.1.cutAt (by omega))]
  rw [Nat.add_assoc,shifted]
  exact h.strip _ (f.next p) _ v ⟨n _ (by omega),by rwa [←Nat.add_assoc]⟩

#print axioms Local.link
end Interval

