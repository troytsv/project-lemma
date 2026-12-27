import LastFrontCount
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem chooseSmall (v : bulk a m j P≠0) :
    ∃ x,P x ∧ small a m j x ∧ ¬wake a (2*m) m (cut a c P x) ∧ tips a m i (cut a c P x)=0 := by
  have := b.le; have := b.lt; have := b.bound; have := e.small
  by_cases d : tips a m i P=0
  · by_cases r : pop P (2*m-2) (2*m+2)≠0
    · obtain ⟨z,l,u,p⟩ := popPoint r
      exact ⟨z,p,.inr (.inl ⟨l,u⟩),b.upper e (.inl ⟨l,u⟩),b.empty e l u⟩
    by_cases t : j+1<h
    · exact ⟨j+1,b.low _ t,.inl ⟨by omega,by omega⟩,
        b.lowQuiet e (by omega) (by omega) (.inr rfl),tipEmpty d⟩
    by_cases y : pop P (j+1) (m-2)≠0
    · obtain ⟨z,l,u,p⟩ := popPoint y
      exact ⟨z,p,.inl ⟨l,u⟩,b.lowQuiet e u l (.inl (by omega)),tipEmpty d⟩
    unfold bulk J at v
    have z : j=0 := by split at v <;> omega
    have p : P (a-1) := by
      apply Classical.byContradiction
      intro no; rw [bit0 no] at v; split at v <;> omega
    exact ⟨a-1,p,.inr (.inr ⟨rfl,z⟩),b.finalQuiet e z (by omega),tipEmpty d⟩
  exact ⟨2*m-2,b.fullR e d (by omega) (by omega),.inr (.inl ⟨by omega,by omega⟩),
    b.upper e (.inl ⟨by omega,by omega⟩),b.empty e (by omega) (by omega)⟩

theorem value : Loss a c (wake a (2*m) m) P ↔
    bulk a m j P%2=0 ∧ tips a m i P%2=0 := by
  induction u : bulk a m j P + tips a m i P using Nat.strongRecOn generalizing h P with
  | ind n ih =>
    rw [recursion,and_iff_right b.quiet]
    constructor
    · intro no
      have low : bulk a m j P%2=0 := by
        by_cases z : bulk a m j P%2=0
        · exact z
        obtain ⟨x,p,s,q,t⟩ := b.chooseSmall e (by omega)
        have := smallCount (c:=c) e s p
        apply False.elim
        apply no
        refine ⟨x,p,?_⟩
        exact (ih (bulk a m j (cut a c P x) + tips a m i (cut a c P x)) (by omega)
          (b.step e p q) rfl).mpr ⟨by omega,by omega⟩
      refine ⟨low,?_⟩
      by_cases z : tips a m i P%2=0
      · exact z
      obtain ⟨x,l,r,p⟩ := popPoint (show tips a m i P≠0 by omega)
      have v : high a m i x := ⟨l,r⟩
      obtain ⟨_,_⟩ := highCount (j:=j) e v p
      apply False.elim
      apply no
      refine ⟨x,p,?_⟩
      exact (ih (bulk a m j (cut a c P x) + tips a m i (cut a c P x)) (by omega)
        (b.step e p (b.upper e (.inr v))) rfl).mpr ⟨by omega,by omega⟩
    rintro ⟨l,r⟩ ⟨x,p,k⟩
    have q := (recursion.mp k).1
    have v := b.step e p q
    rcases b.safeMove e p q with y|y
    · have := smallCount e y p
      have z : tips a m i (cut a c P x) ≤ tips a m i P := by
        unfold tips
        generalize hr : 2*a+i = t
        clear hr
        induction t with
        | zero => exact Nat.le_refl _
        | succ t ht =>
          rw [pop,pop]
          have d : bit (cut a c P x) t ≤ bit P t := by
            unfold bit; split
            · rename_i g; rw [ite_eq_left g.1];exact Nat.le_refl _
            omega
          split <;> omega
      have := (ih (bulk a m j (cut a c P x)+tips a m i (cut a c P x)) (by omega)
        v rfl).mp k
      omega
    obtain ⟨_,_⟩ := highCount (j:=j) e y p
    have := (ih (bulk a m j (cut a c P x)+tips a m i (cut a c P x)) (by omega)
      v rfl).mp k
    omega
end Pocket
#print axioms Pocket.value
end
end EvenG.LastFront
