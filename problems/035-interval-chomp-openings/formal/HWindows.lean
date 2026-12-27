import HBoundary
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def span (l u : Nat) (x : Nat) := l≤x ∧ x<u

theorem windowClear (g : FieldG a c r d m s) (u : i<r) :
    Clearing a c (triple a) (Window a c r d m s i 0)
      (span (2*a+min i s) (3*a+min i s)) (span (3*a+min i s) (3*a+i)) (3*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; unfold span at h; omega
  · intro x y h t; unfold span at h; unfold D at t; omega
  · intro x y h t; unfold span at h t; unfold D; omega
  · intro Q f t; exact t.1 (Ready.ends g.toFrame f.front (by omega) (by omega))
  · intro Q f x w
    have := f.support g w; have := f.toPost.size _ w.1
    unfold span; omega
  · intro Q f x h _; unfold span at h; exact f.still (by omega)
  intro Q f z h p; unfold span at h
  refine ⟨2*a+min i s,⟨by omega,by omega⟩,
    f.front.2.2 _ p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro y v; unfold span at v; unfold D; omega

theorem tallySpan (P : Board) (h : u≤b) : tally b (span l u) P=pop P l u :=
  Gap.intervalPop _ _ (Nat.zero_le l) h (fun _ _ _ => and_comm)

theorem windowLoss (g : FieldG a c r d m s) (f : Window a c r d m s i 0 P) :
    Loss a c (triple a) P ↔
    pop P (2*a+min i s) (3*a+min i s)%2=0 ∧ pop P (3*a+min i s) (3*a+i)%2=0 := by
  rw [(windowClear g f.up).loss f ⟨_,f.toPost.size⟩,tallySpan _ (by omega),tallySpan _ (by omega)]

theorem windowStart (g : FieldG a c r d m s) (k : AllB a c d s P)
    (v : d≤m+i) (u : i<r) (z : i%2=1 ∨ s<i) :
    Window a c r d m s i 0 (cut a c P (a+i)) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨post g k (by omega) u,v,u,z,.inl rfl,?_⟩
  intro j h; exact iff_of_true ⟨k.strip _ (by omega),by unfold D; omega⟩ (Nat.zero_le _)

theorem testWindow (g : FieldG a c r d m s) (k : AllB a c d s P)
    (v : d≤m+i) (u : i<r) (z : i%2=1 ∨ s<i) :
    goodAt a c (triple a) P (a+i) ↔
    (cs a P (min i s) i + ds a P (i-m) (min i s))%2=0 ∧
    ds a P (max (i-m) (min i s)) i%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [goodAt,and_iff_right (show P (a+i) from k.full i (by omega)),
    windowLoss g (windowStart g k v u z),Gap.add _ (j:=3*a) (by omega) (by omega)]
  unfold cs ds C E3
  rw [←offsetPop,←offsetPop,←offsetPop,
    Gap.intervalPop P (cut a c P (a+i)) (show 2*a+min i s≤2*a+min i s by omega)
      (show 2*a+i≤3*a by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a≤3*a+(i-m) by omega)
      (show 3*a+min i s≤3*a+min i s by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega),
    Gap.intervalPop P (cut a c P (a+i)) (show 3*a+min i s≤3*a+max (i-m) (min i s) by omega)
      (show 3*a+i≤3*a+i by omega) (by
        intro y l h; exact and_congr_right fun _=>by unfold D; omega)]

#print axioms testWindow

end
end EvenH
