import IRiftLoss
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def clue (a s : Nat) (P : Board) (t : Nat) :=
  (t+ds a P (s-3) (s-1))%2=1 ∧ ds a P s (s+t)%2=0 ∧
  cs a P s (s+t)%2=bit P (3*a+(s-1))

theorem Calm.count (g : Zone a c r d m s) (f : Calm a c d s P)
    (l : 1≤t) (h : s+t<r) :
    tight a s m (cut a c P (a+(s+t))) ↔ (t+ds a P (s-3) (s-1))%2=1 := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have e : ds a (cut a c P (a+(s+t))) (s-1-m) (s-1) = ds a P (s+t-m) (s-1) := by
    unfold ds E3; rw [←offsetPop,←offsetPop]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro z v w; unfold cut D; exact and_congr_right fun _=>by omega
  unfold tight; rw [e]; unfold ds
  rw [Gap.add _ (j:=s-3) (by omega) (by omega),
    popfull (fun _ v w=>f.still g (by omega) (by omega))]
  omega

theorem Calm.test (g : Zone a c r d m s) (f : Calm a c d s P)
    (l : 1≤t) (h : s+t<r) :
    win a c P (a+(s+t)) ↔ clue a s P t := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  let Q := cut a c P (a+(s+t))
  have e : ds a Q s (s+t) = ds a P s (s+t) :=
    popEq fun _ v u=>and_iff_left (by unfold D; omega)
  have k : cs a Q s (s+t) = cs a P s (s+t) :=
    popEq fun _ v u=>and_iff_left (by unfold D; omega)
  have w : bit Q (3*a+(s-1))=bit P (3*a+(s-1)) := by
    have y : Q (3*a+(s-1)) ↔ P (3*a+(s-1)) := and_iff_left (by unfold D; omega)
    by_cases v : P (3*a+(s-1))
    · rw [bit1 v,bit1 (y.mpr v)]
    rw [bit0 v,bit0 (mt y.mp v)]
  change T a P (s+t) ∧ lose a c Q ↔ _
  rw [and_iff_right (f.all g (by omega)),(f.hit g (by omega) h).loss g,
    f.count g l h,e,k,w,clue]

#print axioms Calm.test
end
end Isle
