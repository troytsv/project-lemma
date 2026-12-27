import INotchLoss
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def hcount (a r s : Nat) (P : Board) := bs a P (s+1) r

theorem Near.price (g : Zone a c r d m s) (f : Near a c r d s P)
    (l : d≤t+m) (u : t<s) :
    Isle.price a r s t (cut a c P (a+t))=1+hcount a r s P+bit P (2*a)+(if t+1=s then 1 else 0) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let Q := fun z=>charged a r s t z ∧ cut a c P (a+t) z
  have b : pop Q 0 (2*a) = 1+hcount a r s P := by
    have w : pop Q 0 (2*a)=pop (T a P) s r := by
      unfold T; rw [←offsetPop]
      apply Gap.intervalPop _ _ (by omega) (by omega)
      intro j v h; unfold Q charged cut
      refine ⟨fun y=>⟨y.2.1,by have := y.1; omega⟩,fun y=>?_⟩
      have := y.2
      exact ⟨.inl (by omega),y.1,by unfold D; omega⟩
    rw [w,Gap.add _ (j:=s+1) (by omega) (by omega),bitPop,bit1 (f.west s (by omega))]
    rfl
  have v : bit Q (2*a)=bit P (2*a) := by
    have w : Q (2*a) ↔ P (2*a) :=
      ⟨fun p=>p.2.1,fun p=>⟨.inr (.inl rfl),p,by unfold D; omega⟩⟩
    by_cases z : P (2*a)
    · rw [bit1 z,bit1 (w.mpr z)]
    rw [bit0 z,bit0 (mt w.mp z)]
  change pop Q 0 (3*a)=_
  rw [Gap.add _ (j:=2*a) (by omega) (by omega),b,Gap.add _ (l:=2*a) (j:=2*a+1)
      (by omega) (by omega),bitPop,v,←Nat.add_assoc]
  congr 1
  split
  · rename_i e
    refine popSingle (x:=2*a+(t-1)) (by omega) (by omega)
      ⟨.inr (.inr ⟨rfl,e⟩),f.saved (t-1) (by omega) (by omega),by unfold D; omega⟩ ?_
    intro j w h p; have := p.1; unfold charged at this; omega
  apply pop0; intro j w h q; have := q.1; unfold charged at this; omega

theorem Near.funds (g : Zone a c r d m s) (l : d≤t+m) (u : t<s) :
    Isle.funds a t (cut a c P (a+t))=ds a P (t-m) t := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  unfold Isle.funds ds E3; rw [←offsetPop]
  apply Gap.intervalPop _ _ (by omega) (by omega)
  intro j v h; exact and_congr_right fun _=>by unfold D; omega
end
end Isle
