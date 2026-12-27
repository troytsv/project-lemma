import DuoPassStopCore
namespace Screen.DuoPass.Stop
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

theorem Small.loss (s : Bounds a c k m) (h : Small a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction eq : count P (5*a+1) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.low h.one (h.hi _ (by omega) (by omega)) x l ⟨p,w⟩
    by_cases v : x=3*a+1
    · subst x;exact (h.left s).reject ⟨p,w⟩
    by_cases v' : x=3*a+2
    · exact h.two (v' ▸ p)
    by_cases u : 4*a<x
    · rcases h.cap _ p with g|g
      · have d:=h.middle s (h.hi _ (by omega : m<m+1) (by omega)) (by omega) (by omega)
        rw [show x=4*a+1 by omega] at p w
        exact (d.flip (by unfold D;omega)).reject ⟨p,w⟩
      subst x;exact ((h.left s).flip (by unfold D;omega)).reject ⟨p,w⟩
    by_cases f : 3*a+m<x
    · exact (h.middle s p f (by omega)).reject ⟨p,w⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    obtain ⟨j,low,hi,q,d⟩:=h.mate s (by omega) (by omega) p
    let R:=duo a c P (3*a+i) (3*a+j)
    have e : cut a c P (3*a+i) (3*a+j):=⟨q,by unfold D;omega⟩
    have dec:=size_down (Q:=R) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a+1) (by omega)
    apply (recursion.mp w).2
    refine ⟨_,e,ih _ (eq ▸ dec) (P:=R) ⟨kept s.toSize h.f (by omega) (by omega),
      ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.one,by unfold D;omega⟩,by unfold D;omega⟩,
      fun z=>h.two z.1.1,fun z l u=>⟨⟨h.hi _ l u,by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.b,by unfold D;omega⟩,by unfold D;omega⟩,
      fun _ p=>h.cap _ p.1.1,?_⟩ rfl⟩
    have :=h.d
    unfold R duo
    rw [← Narrow.toggle (by omega) (by omega) e c,
        ← Narrow.toggle (by omega) (by omega) p c]
    omega

structure Open (a c k m : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ j,j≤a → (P (3*a+j) ↔ j≠2)
  x : P (4*a+1)
  t : ∀ z, P z → z≤4*a+1 ∨ 4*a+k+3≤z ∧ z≤5*a
  b : P (5*a)
  e : pop P (4*a+k+3) (5*a)%2=0

theorem Open.zero (s : Bounds a c k m) (h : Open a c k m P) (l : 3≤i) (u : i≤m) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨j,jl,ju,ne,max⟩ : ∃ j, 3≤j ∧ j≤m ∧ i≠j ∧
      ∀ z,4*a+k+3≤z → z<5*a → P z → z≤4*a+k+i ∨ z≤4*a+k+j := by
    by_cases b : i=m
    · exact ⟨3,by omega,by omega,by omega,by intros;omega⟩
    exact ⟨m,by omega,by omega,by omega,by intros;omega⟩
  have p:=(h.q i (by omega)).mpr (by omega)
  have y:=(h.q j (by omega)).mpr (by omega)
  have e : cut a c P (3*a+i) (3*a+j):=⟨y,by unfold D;omega⟩
  rintro ⟨_,w⟩
  apply (recursion.mp w).2
  refine ⟨_,e,Small.loss s ⟨kept s.toSize h.f (by omega) (by omega),
      ⟨⟨(h.q 0 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(h.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      fun z=>(h.q 2 (by omega)).mp z.1.1 rfl,
      fun z l u=>⟨⟨(h.q z u).mpr (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩,⟨⟨h.b,by unfold D;omega⟩,by unfold D;omega⟩,
      ?_,?_⟩⟩
  · intro z r;rcases h.t _ r.1.1 with q|q
    · exact .inl q
    by_cases d:z=5*a
    · exact .inr d
    have :=max z q.1 (by omega) r.1.1;have :=r.1.2;have :=r.2;unfold D at *;omega
  rw [← Narrow.toggle (by omega) (by omega) e c,
      ← Narrow.toggle (by omega) (by omega) p c,
      popSingle (by omega) (by omega)
      (show CrestPass.hole a P 2 from fun z=>(h.q 2 (by omega)).mp z rfl)]
  intro z l u q;exact Classical.byContradiction (fun t=>q ((h.q z (by omega)).mpr t))
#print axioms Open.zero
end
end Screen.DuoPass.Stop
