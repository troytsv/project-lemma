import GReturn
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

/-- To certify a family of losses one can answer within it or give
    an independent refutation of that particular move. -/
theorem closeFamily {I J : Mark} (h : I P) (b : bounded P)
    (live : ∀ P, I P → ¬J P)
    (step : ∀ P, I P → ∀ x, goodAt a c J P x → ∃ y, cut a c P x y ∧ I (duo a c P x y)) :
    Loss a c J P := by
  obtain ⟨l,f⟩ := b
  induction t : count P l using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine recursion.mpr ⟨live _ h,?_⟩
    rintro ⟨x,w⟩
    obtain ⟨y,q,v⟩ := step _ h x w
    have lt : count (duo a c P x y) l<count P l :=
      size_down (fun _ z=>z.1.1) w.1 (fun p=>p.1.2 (.inl rfl)) l (f _ w.1)
    exact (recursion.mp w.2).2 ⟨_,q,ih _ (t ▸ lt) v (fun _ q=>f _ q.1.1) rfl⟩

theorem Lane.reply (g : F a c r d m s) (f : Lane a c r d m i P)
    (h : bot a P%2=0) (u : low a r P%2=0) (v : high a r P%2=0)
    (q : low a r P≠0) (w : high a r P≠0)
    (l : x<a) (p : P x) : ¬lost a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  have := bd l p c
  intro e; apply (recursion.mp e).2
  by_cases t : i≤x ∧ x≠d+1
  · have k : low a r (cut a c P x)=low a r P := by
      apply popEq; intro j _ k
      rw [hitLow g.toRange l k]
      exact ⟨And.left,fun z=>⟨z,by have := f.gap _ (by omega) z; omega⟩⟩
    exact ⟨_,east g (f.smallStep x) ((hkeep l (by omega)).mpr ⟨f.last g w,by omega⟩)
      (by omega) (by omega)⟩
  by_cases y : x=0
  · subst x
    have u := (armLoss g ((f.smallStep 0).highOnly g (by
      intro j l p; exact p.2 (by unfold D; omega))).1).mp e
    have l := u.2.2; simp at l; omega
  have k : high a r (cut a c P x)%2=0 := by
    by_cases u : x=d+1
    · rw [show high a r (cut a c P x)=0 from pop0
        (fun _ l k z=>z.2 (by unfold D; omega))]
    have z : high a r (cut a c P x)=high a r P := by
      apply popEq; intro j h k
      rw [hitHigh g.toRange (by omega) l h k]
      exact ⟨And.left,fun z=>⟨z,by have := f.gap _ k z; omega⟩⟩
    rwa [z]
  refine ⟨_,west g (f.smallStep x) ((hkeep l (by omega)).mpr ⟨f.zero g q,by omega⟩)
    (by omega) k ?_⟩
  by_cases a0 : x=d+1
  · exact endOff fun z=>z.1.2 (.inl (by omega))
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨⟨f.median g w v,by unfold D; omega⟩,by unfold D; omega⟩

end
end EvenG
