import Bands
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

theorem pairEven (s : Params a c r m) (h : Ready a c m P)
    (k : i%2=0) (d : i≤m) (l : m+i≤j) (u : j≤r+i) (j0 : j<a) :
    Loss a c off (duo a c P i j) := by
  have := s.a0
  have := s.away
  have := s.length
  have := s.cm
  have := s.size
  have := bcount s h
  have := bd (a:=a) (x:=i) (by omega) (h.get (by omega)) c
  have := bd j0 (show cut a c P i j from ⟨h.get (by omega),by unfold D; omega⟩) c
  let Q := duo a c P i j
  have eq (t) (v : t<a) : T a Q t ↔ t<i := by
    have p := h.get (x:=a+t) (by omega)
    unfold T Q duo cut
    rw [s.compare (by omega) v,s.compare j0 v,and_iff_right p]; omega
  have f : Field a c r Q := by
    refine ⟨s.toRange,?_,?_⟩
    · intro t p
      have := p.1.2; have := p.2; unfold D at *; omega
    · intro t z w b o g
      have := (eq _ z).mp w
      exact ⟨⟨h.get (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  have q : high a r Q=0 := pop0 (fun _ x y w => by have := (eq _ y).mp w; omega)
  have t : low a r Q=i := by
    unfold low
    rw [Gap.add _ (j:=i) (by omega) (by omega),popfull (l:=0) (r:=i)
      (by intro _ _ w; exact (eq _ (by omega)).mpr w),pop0 (l:=i) (r:=r) (by
        intro b x y p; have := (eq b (by omega)).mp p; omega),Nat.sub_zero,Nat.add_zero]
  have g : Split a c r Q :=
    ⟨f,fun _ _ _ b l v p => by have := (eq b v).mp p; omega⟩
  exact (loss g).mpr (.inl ⟨by unfold Q duo; omega,by omega,by omega⟩)

theorem pair0 (s : Params a c r m) (h : Ready a c m P) (v : m≤j) (u : j≤r) :
    Loss a c off (duo a c P (a+0) (a+j)) := by
  have := s.a0
  have := s.away
  have := s.length
  have := s.cm
  have := s.eq
  have := s.size
  have := s.em
  have := s.even
  have := bcount s h
  let Q := duo a c P (a+0) (a+j)
  have z : ∀ x, Q x → x<2*a := by
    intro x p
    have := p.1.2; have := p.2; unfold D at *; omega
  have w : ∀ x, x<a → Q x :=
    fun _ x => ⟨⟨h.get (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  have t (i) (l : i<a) : T a Q i ↔ i≠0 ∧ i≠j := by
    have g : P (a+i) := h.get (by omega)
    unfold T Q duo cut
    rw [and_iff_right g]; unfold D; omega
  have f : Full a c r Q :=
    ⟨⟨s.toRange,z,fun _ l _ _ d _ => w _ (by omega)⟩,s.even,s.rd,fun _ d => w _ (by omega),
      fun _ l _ _ d => w _ (by omega)⟩
  have e : bot a Q=a := by unfold bot; rw [popfull (fun i _ => w i),Nat.sub_zero]
  have p : pop (T a Q) 0 a+1=pop (fun i => i≠0) 0 a := by
    refine popDrop (x:=j) (by omega) (by omega) (by omega) ?_
    intro i _ l; exact t i l
  have q : pop (fun i => i≠0) 0 a+1=pop (fun _ => True) 0 a := by
    apply popDrop (x:=0) (by omega) (by omega) trivial
    intro _ _ _; simp
  rw [popfull (P:=fun _ => True) (by intro _ _ _; trivial),Nat.sub_zero] at q
  rw [Gap.add _ (j:=r) (by omega) (by omega)] at p
  have oddmin (b) (g : first a r Q b) : b=1 := by
    have := g.le ((t 1 (by omega)).mpr (by omega))
    have := (t b (by have := g.1; omega)).mp g.2.1
    omega
  apply (full f (by omega)).mpr
  refine ⟨by unfold low high; omega,?_,?_⟩
  · rintro ⟨x,b,_,_,d,e⟩; have := oddmin _ d; omega
  · rintro ⟨_,_,b,d,e,_⟩; have := oddmin _ d; omega

theorem firstRow (s : Params a c r m) (h : Ready a c m P) (l : x<a) :
    losesAfter a c P x := by
  have := s.away
  have := s.length
  have := s.size
  have := s.em
  have := s.even
  by_cases z : x=0 ∨ m≤x ∧ x≤r
  · rcases z with z|⟨g,k⟩
    · subst x
      exact answer (y:=m) ⟨h.get (by omega),by unfold D; omega⟩
        (pairEven s h rfl (by omega) (by omega) (by omega) (by omega))
    · apply answer (y:=0) ⟨h.get (by omega),by unfold D; omega⟩
      rw [swap]; exact pairEven s h rfl (by omega) (by omega) (by omega) l
  by_cases k : x<m
  · by_cases e : x%2=0
    · exact answer (y:=r+x-1) ⟨h.get (by omega),by unfold D; omega⟩
        (pairEven s h e (by omega) (by omega) (by omega) (by omega))
    by_cases g : x=m-1
    · subst x
      apply answer (y:=1) ⟨h.get (by omega),by unfold D; omega⟩
      rw [swap]; exact (arc s h (i:=1) rfl (by omega)).endA
    exact answer (y:=m-1) ⟨h.get (by omega),by unfold D; omega⟩
      (arc s h (i:=x) (by omega) (by omega)).endA
  let i := x-r+x%2
  have d : i%2=0 ∧ i≤m ∧ m+i≤x ∧ x≤r+i := by unfold i; omega
  apply answer (y:=i) ⟨h.get (by omega),by unfold D; omega⟩
  rw [swap]; exact pairEven s h d.1 d.2.1 d.2.2.1 d.2.2.2 l

theorem thirdRow (s : Params a c r m) (h : Ready a c m P) (l : j<m-3) :
    losesAfter a c P (2*a+j) := by
  have := s.away
  have := s.length
  have := s.size
  have := s.em
  apply answer (y:=m-3) ⟨h.get (by omega),by unfold D; omega⟩
  rw [swap]
  exact (arc s h (i:=m-3) (by omega) (by omega)).endC j l

#print axioms firstRow
#print axioms thirdRow
#print axioms pair0
end
end Layers
