import EdgeFifthEdRead
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

structure Line (a c k m u : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  low : 2≤u
  high : u≤m-2
  q0 : P (3*a)
  q1 : ¬P (3*a+1)
  q2 : P (3*a+2)
  top : P (4*a)
  center : ∀ j, u≤j → j≤k+u → P (3*a+j)
  gap : ∀ j, m-1≤j → j≤m → ¬P (3*a+(k+j))
  stop : ∀ z, P z → z≤4*a ∨ z=4*a+k+u
  y : P (4*a+k+u)

theorem check (s : Bounds a c k m) (p : Line a c k m u P) (l : 2*a≤x) (_v : x<3*a)
    (hit : D a c x (4*a+k+u))
    (read : ∀ r b, m+(1+2*r)=k → 3+2*b+3=m →
      let R := cut a c P x
      CrestRead.inside (joint a k R) (Profile.tip a R) b (header b (joint a k R)
        (outside m (Profile.slot a R) r 3))=0) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  obtain ⟨r,eq⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  intro w
  have cap (z) (h : cut a c P x z) : z≤4*a := by
    rcases p.stop _ h.1 with g|rfl
    · exact g
    exact False.elim (h.2 hit)
  have test:=calculate.mp ((lowerBoard s.toSize (CrestWord.certify eq len)
    (p.f.toReady.keep s.toSize l) cap).mpr w.2)
  have z:=read r b eq len
  exact Nat.zero_ne_one (z.symm.trans test)

theorem Line.slot (_s : Bounds a c k m) (p : Line a c k m u P) (j : Nat) (v : j<a)
    (z : Nat) (h : z<a) : cut a c P (2*a+j) (2*a+z) ↔ z≠j := by
  simp only [cut,D,p.f.haveAt _ (by omega : 2*a≤2*a+z) (by omega),true_and];omega

theorem Line.qslot (s : Bounds a c k m) (_p : Line a c k m u P) (j : Nat) (v : j<a)
    (z : Nat) (h : z<a) :
    cut a c P (2*a+j) (3*a+z) ↔ P (3*a+z) ∧ (z<j ∨ j+k<z) := by
  have :=s.sum
  exact ⟨fun e=>⟨e.1,by have :=e.2;unfold D at this;omega⟩,fun e=>⟨e.1,by unfold D;omega⟩⟩
#print axioms check
end
end Screen.DuoPass.EdgeFifth.Solo
