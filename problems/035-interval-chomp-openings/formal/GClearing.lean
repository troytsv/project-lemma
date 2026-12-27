import GPeel
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}
theorem upper (g : F a c r d m s) :
    Clearing a c (bell d m) (Peeling a c r d m) (middle a) (peaks a r) (2*a+r) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨?_,?_,?_,fun _ s => s.shut,?_,?_,?_⟩
  · intro x h; unfold middle peaks at h; omega
  · intro x y h v; unfold middle peaks at h; unfold D at v; omega
  · intro x y h v; unfold peaks at h; unfold middle at v; unfold D; omega
  · intro Q s x p
    have := noBase g s p; have := s.short x p.1
    unfold middle peaks; omega
  · intro Q s x h _
    unfold middle peaks at h
    refine ⟨s.row.cutAt (by omega),mt (guardUp g (by omega)).mp s.shut,?_,
      fun z p => s.short z p.1,s.all.after g (by omega)⟩
    rw [show bot a (cut a c Q x)=bot a Q from popEq (fun z _ v=>before (by omega))]
    exact s.even
  intro Q s y l p
  unfold peaks at l
  refine ⟨a,⟨by omega,by omega⟩,s.row.2.2 y p _ (.inr (by omega)) (by unfold D; omega),?_⟩
  intro z q; unfold peaks at q; unfold D; omega

theorem peel (g : F a c r d m s) (s : Peeling a c r d m P) :
    Loss a c (bell d m) P ↔ pop P a (2*a)%2=0 ∧ pop P (2*a) (2*a+r)%2=0 := by
  have e : tally (2*a+r) (middle a) P=pop P a (2*a) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  have z : tally (2*a+r) (peaks a r) P=pop P (2*a) (2*a+r) :=
    Gap.intervalPop _ _ (Nat.zero_le _) (by omega) fun _ _ _ => and_comm
  rw [(upper g).loss s ⟨_,s.short⟩,e,z]


theorem row (f : Full a c d P) : GRow a c d P := ⟨f.1,by intro; omega,f.2.2⟩

theorem headA (g : F a c r d m s) (f : Full a c d P) (p : i≤d+1) : P i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact f.2.1 _ (by omega) (.inl (by omega))

theorem anyHead (g : F a c r d m s) (f : Full a c d P) (p : i≤d+1) :
    P i ∧ bot a (cut a c P i)%2=0 ∧ ¬bell d m (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have h := headA g f p
  have t := bd (a:=a) (by omega) h c
  have := bottom g f
  refine ⟨h,by omega,?_⟩
  by_cases l : i=m-1
  · intro w
    have e : pop (cut a c P i) 0 (m-1)=m-1 := by
      rw [popfull (fun j _ u=>(before (by omega)).mpr (headA g f (by omega))),Nat.sub_zero]
    have := w.1; omega
  exact shut (i:=m-1) (by omega) (by omega)
    ⟨headA g f (by omega),by unfold D; omega⟩

end
end EvenG
