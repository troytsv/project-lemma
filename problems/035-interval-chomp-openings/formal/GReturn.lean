import GLane
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem east (g : F a c r d m s) (f : Lane a c r d m i P)
    (q : P (d+1)) (e : bot a P%2=1) (o : low a r P%2=0) :
    win a c d m P (d+1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.edge
  have u := (f.smallStep (d+1)).lowOnly g (by
    intro j l h t; exact t.2 (by unfold D; omega))
  refine ⟨q,armEven g u.1 (endOff fun z=>z.2 (.inl rfl)) ?_ ?_⟩
  · have := bd (a:=a) (by omega) q c; omega
  have v : low a r (cut a c P (d+1))=low a r P := by
    apply popEq
    intro j _ h
    rw [hitLow g.toRange (by omega) h]
    exact ⟨And.left,fun p=>⟨p,by have := f.gap _ (by omega) p; omega⟩⟩
  rwa [u.2,v]

theorem west (g : F a c r d m s) (f : Lane a c r d m i P)
    (q : P 0) (e : bot a P%2=1) (o : high a r P%2=0) (h : ¬bell d m (cut a c P 0)) :
    win a c d m P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have u := (f.smallStep 0).highOnly g (by
    intro j l t; exact t.2 (by unfold D; omega))
  refine ⟨q,armEven g u.1 h ?_ ?_⟩
  · have := bd (a:=a) (by omega) q c; omega
  have v : high a r (cut a c P 0)=high a r P :=
    popEq fun _ l u=>and_iff_left (by unfold D; omega)
  rwa [u.2,v]

theorem Lane.zero (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : low a r P≠0) : P 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨j,_,l,p⟩ := popPoint n
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

theorem Lane.last (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : high a r P≠0) : P (d+1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  obtain ⟨j,v,l,p⟩ := popPoint n
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

theorem Lane.median (g : F a c r d m s) (f : Lane a c r d m i P)
    (n : high a r P≠0) (e : high a r P%2=0) : P (m-1) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases h : pop (T a P) r (a-1)=0
  · unfold high at *
    have w : pop (T a P) r a = bit (T a P) (a-1) := by
      rw [Gap.add _ (j:=a-1) (by omega) (by omega),h,Nat.zero_add]
      exact (bitPop (T a P) (a-1) |>.trans (Eq.refl _)) |> fun t=>by rwa [Nat.sub_add_cancel (by omega)] at t
    rcases digit (T a P) (a-1) with ⟨y,_⟩|⟨y,_⟩ <;> omega
  obtain ⟨j,v,l,p⟩ := popPoint h
  exact f.row.2.2 _ p _ (.inl (by omega)) (by unfold D; omega)

end
end EvenG
