import IStripe
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Ready.lastReply (g : Shape a c r d m) (f : Ready a c d P) (q : stripe a r P)
    (p : P a) : win a c (cut a c P (a-1)) 1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have t : P (a-1) := f.2.1 _ (by omega) (.inr (by omega))
  have k : cut a c P (a-1) 1 := (before (by omega)).mpr (f.2.1 _ (by omega) (.inl (by omega)))
  have full (j) (l : a+r+1≤j) (u : j<2*a-1) : duo a c P (a-1) 1 j := by
    rw [duo_eq]
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show a≤j by omega)
    exact ⟨q _ (by omega) (by omega),by unfold Gone D; omega⟩
  have cap (j) (h : a<j) (v : duo a c P (a-1) 1 j) : a+r<j ∧ j≤2*a-2 := by
    rw [duo_eq] at v; have := v.2; unfold Gone D at this; omega
  refine ⟨k,Link.loss g (b:=2) (P:=duo a c P (a-1) 1)
    ⟨⟨(f.row.next _).next _,.inr rfl,full _ (by omega) (by omega),cap,?_,?_⟩,?_,?_⟩⟩
  · intro u; exact False.elim (u.1.2 (.inl rfl))
  · rw [duo_eq]; exact ⟨p,by unfold Gone D; omega⟩
  · have h : tc a (duo a c P (a-1) 1)=pop allPts (a+r+1) (2*a-1) := by
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro z l y; rw [and_iff_right (show allPts z from trivial)]
      exact ⟨fun v=>by have := cap _ l v; omega,fun v=>full _ v.1 v.2⟩
    rw [h,popfull (by intros; trivial)]; omega
  unfold duo
  have := bd (a:=a) (by omega) t c
  have := bd (a:=a) (by omega) k c
  have := f.count g; omega

theorem Ready.westGone (g : Shape a c r d m) (f : Ready a c d P) (q : stripe a r P)
    (p : ¬P a) : win a c P 1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  rw [f.odd g q (by omega) (by omega) (by decide)]
  unfold bs cs
  rw [pop0 (P:=T a P) (by intro j l h v; exact p (by simpa only [T,show j=0 by omega,Nat.add_zero] using v)),
    pop0 (P:=C a P) (by intro j _ h v; exact p (f.2.2 _ v _ (.inr (by omega)) (by unfold D; omega)))]
  decide

#print axioms Ready.lastReply
end
end Isle
