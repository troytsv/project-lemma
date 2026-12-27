import IBase
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem clearOdd (h : bot a P%2=1) (w : wiper a c a P) : ¬lose a c P := by
  by_cases k : ∃ y, a≤y ∧ P y
  · obtain ⟨y,l,p⟩ := k
    obtain ⟨x,b,u,z⟩ := w y l p
    have := bd b u c
    exact fun j=>deny j (x:=x) ⟨u,(bare (by
      intro t q; exact Nat.lt_of_not_ge fun v=>q.2 (z _ v q.1))).mpr (by omega)⟩
  intro j
  have := (bare (fun y p=>Nat.lt_of_not_ge fun n=>k ⟨y,n,p⟩)).mp j
  omega

structure Tower (a c r : Nat) (P : Board) : Prop where
  bound : ∀ z, P z → z<2*a+r
  first : wiper a c a P
  second : ∀ z, 2*a≤z → P z → P a
  parity : bot a P%2=0

theorem tower (g : Range a c r) :
    Clearing a c off (Tower a c r) (span a (2*a)) (span (2*a) (2*a+r)) (2*a+r) := by
  have := g.eq; have := g.wide; have := g.pos
  refine ⟨?_,?_,?_,fun _ _ v=>v,?_,?_,?_⟩
  · intro x h; unfold span at h; omega
  · intro x y h v; unfold span at h; unfold D at v; omega
  · intro x y h v; unfold span at h v; unfold D; omega
  · intro Q f x w
    have u := f.bound _ w.1
    suffices a≤x by unfold span; omega
    apply Nat.le_of_not_gt; intro q
    have := bd q w.1 c; have := f.parity
    exact clearOdd (by omega) (f.first.after _) w.2
  · intro Q f x h _
    unfold span at h
    refine ⟨fun z v=>f.bound _ v.1,f.first.after _,?_,?_⟩
    · intro z l p; exact ⟨f.second z l p.1,fun v=>p.2
        (v.trans (by have := f.bound _ p.1; unfold D; omega))⟩
    rw [under (by omega)]; exact f.parity
  intro Q f z h p
  unfold span at h
  exact ⟨a,⟨by omega,by omega⟩,f.second z h.1 p,by intro y v; unfold span at v; unfold D; omega⟩

theorem towerLoss (g : Range a c r) (b : Tower a c r P) :
    lose a c P ↔ above a P%2=0 ∧ pop P (2*a) (2*a+r)%2=0 := by
  rw [lose,(tower g).loss b ⟨_,b.bound⟩,tallySpan _ (by omega),tallySpan _ (by omega)]

theorem pairLoss (g : Range a c r) (b : ∀ z, P z → z<2*a)
    (k : wiper a c a P) (l : bot a P%2=0) (u : above a P%2=0) : lose a c P := by
  exact (towerLoss g ⟨fun z p=>by have := b z p; omega,k,
    fun z v p=>False.elim (Nat.not_lt.mpr v (b z p)),l⟩).mpr
      ⟨u,by rw [pop0 (by intro z v _ p; have := b z p; omega)]⟩
end
end Isle
