import CBoard
import EvenAnswers
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

def zone (l r x : Nat) := l≤x ∧ x<r
variable {l r : Nat}

structure Twins (a p l r : Nat) (P Q : Pos) : Prop where
  start : p≤l
  stop : r≤a-3
  same : ∀ z, ¬zone l r z → (P z ↔ Q z)
  size : pop P l r%2 = pop Q l r%2
  profile : ∀ i j z, zone l r i → zone l r j → ¬zone l r z → P z →
    (D a (p+4) i z ↔ D a (p+4) j z)
  survive : ∀ i z, zone l r i → ¬zone l r z → P z → D a (p+4) i z →
    ∃ j, zone l r j ∧ P j ∧ Q j

theorem Twins.symm (h : Twins a p l r P Q) : Twins a p l r Q P := by
  refine ⟨h.start,h.stop,fun z w=>(h.same z w).symm,h.size.symm,
    fun i j z u v w t=>h.profile i j z u v w ((h.same z w).mpr t),?_⟩
  intro i z u v w d
  obtain ⟨k,b,x,y⟩ := h.survive _ _ u v ((h.same z v).mpr w) d
  exact ⟨k,b,y,x⟩

theorem Twins.testEq (h : Twins a p l r P Q) :
    EvenCut.earlier a (p+4) P ↔ EvenCut.earlier a (p+4) Q := by
  have := h.start; have := h.stop
  unfold EvenCut.earlier
  refine exists_congr fun t=>and_congr_right fun _=>and_congr_right fun n=>?_
  have u : pop P (a-3) (a-1)=pop Q (a-3) (a-1) :=
    popEq fun z w _=>h.same z (by unfold zone; omega)
  have v : pop P a (a+t)=pop Q a (a+t) :=
    popEq fun z w _=>h.same z (by unfold zone; omega)
  have w : pop P 0 t=pop Q 0 t :=
    popEq fun z _ w=>h.same z (by unfold zone; omega)
  unfold bit
  rw [u,v,w,propext (h.same (a-1) (by unfold zone; omega))]

theorem Twins.outside (h : Twins a p l r P Q) (e : ¬zone l r x) :
    Twins a p l r (cut a (p+4) P x) (cut a (p+4) Q x) := by
  have := h.stop
  have eq : ∀ R, pop (cut a (p+4) R x) l r=pop R l r := fun R=>
    popEq fun z u v => and_iff_left (by unfold zone at e; unfold D; omega)
  refine ⟨h.start,h.stop,fun z f=>and_congr (h.same z f) Iff.rfl,by rw [eq,eq,h.size],
    fun _ _ _ g j k t=>h.profile _ _ _ g j k t.1,?_⟩
  intro i z u v w d
  obtain ⟨k,b,x₁,y₁⟩ := h.survive _ _ u v w.1 d
  have b₁ : ¬D a (p+4) x k := by unfold zone at e b; unfold D; omega
  exact ⟨k,b,⟨x₁,b₁⟩,y₁,b₁⟩

theorem twinDrop (u : zone l r x) (h : r≤a-3) (v : P x) :
    pop (cut a (p+4) P x) l r + 1=pop P l r := by
  apply popDrop u.1 u.2 v
  intro z u₁ u₂
  unfold cut
  exact and_congr Iff.rfl (by unfold zone at u; unfold D; omega)

theorem Twins.inside (h : Twins a p l r P Q) (u : zone l r x) (v : zone l r y)
    (b : P x) (c : Q y) : Twins a p l r (cut a (p+4) P x) (cut a (p+4) Q y) := by
  refine ⟨h.start,h.stop,?_,?_,fun _ _ _ g j k t=>h.profile _ _ _ g j k t.1,?_⟩
  · intro z e
    unfold cut
    rw [←h.same z e]
    exact and_congr_right fun m=>not_congr (h.profile _ _ _ u v e m)
  · have := twinDrop (p:=p) u h.stop b
    have := twinDrop (p:=p) v h.stop c
    have := h.size
    omega
  intro i z g e q d
  exact (q.2 ((h.profile i x _ g u e q.1).mp d)).elim

theorem Twins.pair (h : Twins a p l r P Q) (u : zone l r x) (v : zone l r y)
    (b : P x) (c : P y) (d : y≠x) (none : ¬∃ j, zone l r j ∧ Q j) :
    cut a (p+4) P x y ∧ Twins a p l r (duo a (p+4) P x y) Q := by
  have := h.stop
  have cy : cut a (p+4) P x y := ⟨c,by unfold zone at u v; unfold D; omega⟩
  have no : ∀ j z, zone l r j → ¬zone l r z → P z → ¬D a (p+4) j z := by
    intro j z f m t g
    obtain ⟨k,l,_,s⟩ := h.survive _ _ f m t g
    exact none ⟨k,l,s⟩
  refine ⟨cy,h.start,h.stop,?_,?_,fun _ _ _ g j k t=>h.profile _ _ _ g j k t.1.1,?_⟩
  · intro z e
    rw [←h.same z e]
    exact ⟨fun m=>m.1.1,fun m=>⟨⟨m,no x _ u e m⟩,no y _ v e m⟩⟩
  · have := twinDrop (p:=p) u h.stop b
    have := twinDrop (p:=p) v h.stop cy
    have := h.size
    unfold duo; omega
  intro i z g e q ne
  exact (no i z g e q.1.1 ne).elim

end
end Current.Fan
