import LastFrontValue
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

theorem initial (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (u : i<m-2) (l : j<i) (v : P (a+j)) (d : ∀ z,z<j → ¬P (a+z))
    (q : ¬wake a (2*m) m (cut a c P i)) :
    Pocket a c m i j i (cut a c P i) := by
  have := e.eq; have := e.cm
  refine ⟨f.cutAt (by omega),u,by omega,l,fun t h=>⟨low _ (by omega),by unfold D;omega⟩,
    fun p=>p.2 (.inl rfl),⟨v,by unfold D;omega⟩,fun t h b=>d _ h b.1,?_,q⟩
  intro x w
  have := w.2
  unfold D at this
  omega

theorem opening (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (u : i<m-2) (l : j<i) (v : P (a+j)) (d : ∀ z,z<j → ¬P (a+z))
    (q : ¬wake a (2*m) m (cut a c P i)) :
    goodAt a c (wake a (2*m) m) P i ↔
      pop P (2*a-m+i) (2*a+i)%2=0 ∧
      (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then J a P else 0))%2=0 := by
  have := e.eq; have := e.cm; have := e.small
  have b := initial e f low u l v d q
  have y := lowCount (a:=a) (c:=c) (l:=j+1) (r:=m-2) (by omega) (low i u)
  rw [ite_eq_left (by omega),popfull (fun t _ h=>low t h)] at y
  have v1 : pop (cut a c P i) (2*m-2) (2*m+2) = pop P (2*m-2) (2*m+2) :=
    popEq (fun z _ _=>and_iff_left (by unfold D;omega))
  have v2 : J a (cut a c P i)=J a P := by
    unfold J bit
    rw [propext (show cut a c P i (a-1) ↔ P (a-1) from and_iff_left (by unfold D;omega))]
  have v3 : tips a m i (cut a c P i) = pop P (2*a-m+i) (2*a+i) :=
    popEq (fun z _ _=>and_iff_left (by unfold D;omega))
  rw [goodAt,and_iff_right (low i u),b.value e,bulk,v1,v2,v3]
  omega

theorem pMove (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (pin : P (a-1)) (u : i<m-2) : goodAt a c (wake a (2*m) m) P i ↔
    Wn a P 0 i%2=1 ∧ pop P (2*a-m+i) (2*a+i)%2=0 ∧
    ∃ j,j<i ∧ P (a+j) ∧ (∀ z,z<j → ¬P (a+z)) ∧
      (pop P (2*m-2) (2*m+2)+(m-4-j)+(if j=0 then 1 else 0))%2=0 := by
  constructor
  · intro w
    have q := (recursion.mp w.2).1
    have n := mt (first e low pin u).mpr q
    have o : Wn a P 0 i%2=1 := by omega
    obtain ⟨x,l,r,p,z⟩ := popMin (show Wn a P 0 i≠0 by omega)
    have v : P (a+(x-a)) := by rwa [show a+(x-a)=x by omega]
    have d : ∀ y,y<x-a → ¬P (a+y) := fun y _=>z (a+y) (by omega) (by omega)
    obtain ⟨t,b⟩ := (opening e f low u (by omega) v d q).mp w
    rw [J,bit1 pin] at b
    exact ⟨o,t,x-a,by omega,v,d,b⟩
  rintro ⟨o,t,j,l,v,d,b⟩
  have q := mt (first e low pin u).mp (show Wn a P 0 i%2≠0 by omega)
  rw [opening e f low u l v d q,J,bit1 pin]
  exact ⟨t,b⟩

theorem pOff (e : Edge a c m) (f : Current a c (2*m) m P) (low : ∀ z,z<m-2 → P z)
    (pin : ¬P (a-1)) (w : lone a m P) (l : 1≤i) (u : i<m-2) :
    goodAt a c (wake a (2*m) m) P i ↔
    pop P (2*a-m+i) (2*a+i)%2=0 ∧ (pop P (2*m-2) (2*m+2)+(m-4))%2=0 := by
  have := e.eq
  have d : lone a m (cut a c P i) :=
    ⟨⟨w.1,by unfold D;omega⟩,fun t l r p=>w.2 t l r p.1⟩
  rw [opening e f low u (j:=0) l w.1 (fun _ t=>False.elim (by omega)) d.silent,J,bit0 pin]
  rfl

#print axioms pMove
#print axioms pOff
end
end EvenG.LastFront
