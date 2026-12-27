import IPrice
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def smallTest (a r m s : Nat) (P : Board) (t : Nat) :=
  t+m≥s+2 ∧ t<s ∧ t%2=1 ∧ (hcount a r s P+bit P (2*a))%2=(if t=s-1 then 0 else 1) ∧
    ds a P (t-m) t%2=0

theorem Near.smallTest (g : Zone a c r d m s) (f : Near a c r d s P) (u : t≤s) :
    win a c P (a+t) ↔ Isle.smallTest a r m s P t := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  by_cases l : d≤t+m ∧ t<s ∧ t%2=1
  · have b := f.hit g l.1 l.2.1 l.2.2
    have w : win a c P (a+t) ↔ lose a c (cut a c P (a+t)) := and_iff_right (f.west t u)
    rw [w,b.loss g,f.price g l.1 l.2.1,Near.funds g l.1 l.2.1,Isle.smallTest]
    split <;> split <;> omega
  refine iff_of_false (fun w=>?_) (by unfold Isle.smallTest; omega)
  have q : underA a c (cut a c P (a+t)) := by
    by_cases z : t=0
    · exact f.drop g.toShape (by omega) w.1 (by omega)
    by_cases j : t+m<d
    · exact f.low g (by omega) j
    exact f.evenFail g (by omega) u (by omega)
  obtain ⟨_,_,p⟩ := q
  exact deny w.2 p

def weak (a c s : Nat) (P : Board) := ∃ t, t≤s ∧ win a c P (a+t)

theorem Near.miss (g : Zone a c r d m s) (f : Near a c r d s P) (l : ¬P (2*a)) :
    weak a c s P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let t := if hcount a r s P%2=0 then s-1 else s-3
  have w : t+m≥s+2 ∧ t<s ∧ t%2=1 ∧
      (hcount a r s P+bit P (2*a))%2=(if t=s-1 then 0 else 1) := by
    rw [bit0 l]; unfold t; split <;> split <;> omega
  refine ⟨t,by omega,(f.smallTest g (by omega)).mpr ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,?_⟩⟩
  unfold ds
  rw [pop0 (by intro z j h p; exact l (f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega)))]

#print axioms Near.smallTest
end
end Isle
