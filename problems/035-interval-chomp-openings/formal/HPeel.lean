import HPure
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

structure Thin (a c r d : Nat) (P : Board) : Prop where
  row : Row a c d P
  shut : ¬triple a P
  even : bot a P%2=0
  short : ∀ z, P z → z<2*a+r
  all : wiper a c d P

def middle (a : Nat) (x : Nat) := a≤x ∧ x<2*a
def peaks (a r : Nat) (x : Nat) := 2*a≤x ∧ x<2*a+r

theorem Threat (g : Frame a c r d) (s : Thin a c r d P) (p : goodAt a c (triple a) P x) :
    a≤x := by
  apply Nat.le_of_not_gt; intro u
  have := bd u p.1 c; have := s.even
  exact wipes g (next s.row x) (recursion.mp p.2).1 (by omega) (s.all.after _) p.2

theorem upper (g : Frame a c r d) :
    Clearing a c (triple a) (Thin a c r d) (middle a) (peaks a r) (2*a+r) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨?_,?_,?_,fun _ s => s.shut,?_,?_,?_⟩
  · intro x h; unfold middle peaks at h; omega
  · intro x y h v; unfold middle peaks at h; unfold D at v; omega
  · intro x y h v; unfold peaks at h; unfold middle at v; unfold D; omega
  · intro Q s x p
    have := Threat g s p; have := s.short x p.1
    unfold middle peaks; omega
  · intro Q s x h _
    unfold middle peaks at h
    refine ⟨next s.row x,mt (sameGuard g (.inr (by omega))).mp s.shut,?_,
      fun z p => s.short z p.1,s.all.after _⟩
    rw [show bot a (cut a c Q x)=bot a Q from popEq (fun z _ v=>before (by omega))]
    exact s.even
  intro Q s y l p
  unfold peaks at l
  refine ⟨a,⟨by omega,by omega⟩,s.row.2.2 y p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro z q; unfold peaks at q; unfold D; omega

theorem peel (g : Frame a c r d) (s : Thin a c r d P) :
    Loss a c (triple a) P ↔ pop P a (2*a)%2=0 ∧ pop P (2*a) (2*a+r)%2=0 := by
  have e : tally (2*a+r) (middle a) P=pop P a (2*a) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  have z : tally (2*a+r) (peaks a r) P=pop P (2*a) (2*a+r) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  rw [(upper g).loss s ⟨_,s.short⟩,e,z]

theorem ordinary (g : Frame a c r d) (f : Ready a c d P) (u : i<d) :
    P i ∧ bot a (cut a c P i)%2=0 ∧ ¬triple a (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have p := f.2.1 i (by omega) (.inl u)
  have := bd (a:=a) (by omega) p c
  have := f.bot g
  exact ⟨p,by omega,mt (sameGuard g (.inl (by omega))).mp
    (fun w => w.1 (f.ends g (by omega) (by omega)))⟩

end
end EvenH
