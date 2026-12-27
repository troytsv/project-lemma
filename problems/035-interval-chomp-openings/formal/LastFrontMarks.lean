import GXBase
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t : Nat} {P : Board}

structure Edge (a c m : Nat) : Prop where
  small : 7≤m
  eq : a=4*m
  cm : c=m+1
  odd : m%2=1

theorem Edge.field (e : Edge a c m) : F a c (a-m) (2*m) m (2*m-2) := by
  obtain ⟨_,_,_,_⟩ := e
  have g := EvenH.field (a:=a) (c:=c) (by omega) (by omega) (by omega) (by omega)
  rw [show a+1-c=a-m by omega, show a+2-2*c=2*m by omega, show c-1=m by omega,
    show a-2*c=2*m-2 by omega] at g
  exact g

theorem physical (e : Edge a c m) :
    Local a c off (Physical.Board a c) (8*a-2*c+(2*a+2*m))
      (coast a (2*m) m) (wake a (2*m) m) := fromD e.field

structure Hole (a m h : Nat) (P : Board) : Prop where
  bound : h<m-2
  low : ∀ i,i<h → P i
  miss : ¬P h
  pin : P (a-1)
  last : ∀ j,h≤j → j<m-1 → ¬P (a+j)

theorem Hole.test (b : Hole a m h P) :
    wake a (2*m) m P ↔ Wn a P 0 h%2=0 := by
  have := b.bound
  simp only [wake,shallow,J,bit1 b.pin]
  constructor
  · rintro ⟨t,_,u,z,v⟩
    by_cases l : t≤h
    · unfold lead at z
      rw [popfull (fun i _ y=>b.low i (by omega))] at z
      omega
    unfold Wn at *
    rw [Gap.add _ (j:=a+h) (by omega) (by omega),pop0 (l:=a+h) (r:=a+t)
      (fun z l u p=>b.last (z-a) (by omega) (by omega) (by rwa [show a+(z-a)=z by omega]))] at v
    omega
  intro o
  refine ⟨h+1,by omega,by omega,?_,?_⟩
  · unfold lead
    rw [show min (h+1) (m-2)=h+1 by omega,pop,ite_eq_left (Nat.zero_le h),
      bit0 b.miss,popfull (fun i _ y=>b.low i y)]
    omega
  unfold Wn at *
  rw [show a+(h+1)=a+h+1 by omega,pop,ite_eq_left (show a+0≤a+h by omega),
    bit0 (b.last h (by omega) (by omega))]
  omega

theorem firstHole (e : Edge a c m) (low : ∀ i,i<m-2 → P i)
    (pin : P (a-1)) (u : i<m-2) : Hole a m i (cut a c P i) := by
  have := e.eq; have := e.cm
  exact ⟨u,fun j _=>⟨low j (by omega),by unfold D; omega⟩,
    fun p=>p.2 (.inl rfl),⟨pin,by unfold D; omega⟩,fun j _ _ p=>p.2 (by unfold D; omega)⟩

theorem first (e : Edge a c m) (low : ∀ i,i<m-2 → P i)
    (pin : P (a-1)) (u : i<m-2) :
    wake a (2*m) m (cut a c P i) ↔ Wn a P 0 i%2=0 := by
  have := e.eq
  rw [(firstHole e low pin u).test,Wn,Wn,
    show pop (cut a c P i) (a+0) (a+i)=pop P (a+0) (a+i) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]

theorem Hole.child (e : Edge a c m) (b : Hole a m h P) (u : i<m-2) :
    Hole a m (min i h) (cut a c P i) := by
  have := e.eq; have := e.cm; have := b.bound
  refine ⟨by omega,fun j _=>⟨b.low j (by omega),by unfold D; omega⟩,?_,
    ⟨b.pin,by unfold D; omega⟩,?_⟩
  · intro p
    by_cases t : i≤h
    · exact p.2 (by unfold D; omega)
    exact b.miss (by rw [show h=min i h by omega]; exact p.1)
  intro j l w p
  by_cases t : h≤j
  · exact b.last j t w p.1
  exact p.2 (by unfold D; omega)

theorem second (e : Edge a c m) (b : Hole a m h P) (u : i<m-2) :
    wake a (2*m) m (cut a c P i) ↔ Wn a P 0 (min i h)%2=0 := by
  have := e.eq
  rw [(Hole.child e b u).test,Wn,Wn,
    show pop (cut a c P i) (a+0) (a+min i h)=pop P (a+0) (a+min i h) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]

theorem takeW (e : Edge a c m) (b : Hole a m h P) (u : j<h) (p : P (a+j)) :
    wake a (2*m) m (cut a c P (a+j)) ↔ Wn a P 0 h%2=1 := by
  have := e.eq; have := b.bound
  have v : Hole a m h (cut a c P (a+j)) :=
    ⟨b.bound,fun i w=>⟨b.low i w,by unfold D; omega⟩,fun r=>b.miss r.1,
      ⟨b.pin,by unfold D; omega⟩,fun t l w r=>b.last t l w r.1⟩
  rw [v.test,Wn,Wn]
  have := popDrop (l:=a+0) (r:=a+h) (Q:=cut a c P (a+j)) (by omega) (by omega) p
    (fun i _ _=>and_congr_right fun _=>by unfold D; omega)
  omega

def lone (a m : Nat) (P : Board) : Prop := P a ∧ ∀ j, 1≤j → j<m-1 → ¬P (a+j)

theorem full (low : ∀ i,i<m-2 → P i) (pin : P (a-1)) : ¬wake a (2*m) m P := by
  simp only [wake,shallow,J,bit1 pin]
  rintro ⟨t,_,u,b,_⟩
  rw [leadFull low u] at b
  omega

theorem takeJ (e : Edge a c m) (low : ∀ i,i<m-2 → P i) :
    ¬wake a (2*m) m (cut a c P (a-1)) ↔ lone a m P := by
  have := e.eq; have := e.small
  have t : ∀ i,i<m-2 → cut a c P (a-1) i := fun i u=>⟨low i u,by unfold D; omega⟩
  have off : ¬ cut a c P (a-1) (a-1) := fun p=>p.2 (.inl rfl)
  have w : ∀ z,1≤z → z<m →
      (shallow a m (cut a c P (a-1)) z ↔ pop P a (a+z)%2=0) := by
    intro z l u
    rw [shallow,J,bit0 off,leadFull t u,Wn,
      show pop (cut a c P (a-1)) (a+0) (a+z)=pop P a (a+z) from
      popEq (fun j _ _=>and_iff_left (by unfold D; omega))]
    omega
  simp only [wake]
  constructor
  · intro r
    have o : ∀ z,1≤z → z<m → pop P a (a+z)%2=1 := by
      intro z l u
      have n : ¬pop P a (a+z)%2=0 := fun b=>r ⟨z,l,u,(w z l u).mpr b⟩
      omega
    constructor
    · apply Classical.byContradiction
      intro p
      have f := o 1 (by omega) (by omega)
      rw [pop0 (fun j l u=>by rw [show j=a by omega];exact p)] at f
      omega
    intro j l u p
    have f := o (j+1) (by omega) (by omega)
    rw [show a+(j+1)=a+j+1 by omega,pop,ite_eq_left (show a≤a+j by omega),bit1 p] at f
    have := o j l (by omega)
    omega
  rintro ⟨p,v⟩ ⟨z,l,u,b⟩
  have f := (w z l u).mp b
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),
    popfull (fun i l u=>by rw [show i=a by omega];exact p),
    pop0 (fun i l u=>by rw [show i=a+(i-a) by omega];exact v _ (by omega) (by omega))] at f
  omega

#print axioms physical
#print axioms full
#print axioms takeJ
#print axioms first
#print axioms second
#print axioms takeW
end
end EvenG.LastFront
