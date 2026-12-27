import DuoPassWBase
import ZeroPassHBoth
import CrestPassForkExtended
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
open Dawn
namespace Wing



open ZeroRead.Spur
variable {t L : Nat}

theorem Block.middle (s : Bounds a c k m) (p : Block a c k m L P)
    (l : m-1≤j) (u : j≤k+3) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  obtain ⟨Q,g,h⟩:=p.slim s
  rintro ⟨x,d⟩
  have r : cut a c P (3*a+j)=cut a c Q (3*a+j) := by
    funext y;apply propext;rw [cut,cut,h]
    constructor
    · intro z
      have :=p.top _ z.1;have :=z.2;unfold D at this
      exact ⟨⟨z.1,by omega⟩,z.2⟩
    exact fun z=>⟨z.1.1,z.2⟩
  exact (Interval.recursion.mp (g.loss s)).2 ⟨_,(h _).mpr ⟨x,by omega⟩,r ▸ d⟩

theorem Block.last (s : Bounds a c k m) (p : Block a c k m L P) :
    ¬goodAt a c off P (3*a+(k+m)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨r,d⟩
  let Q:=cut a c P (3*a+(k+m))
  have f : Room a c (3*a) Q:=⟨p.f.toReady.keep s.toSize (by omega),
    fun x l u=>⟨p.f.haveAt _ l u,by unfold D;omega⟩⟩
  refine Fork.extended s f (fun j t=>⟨p.q _ t,by unfold D;omega⟩)
    (fun p=>p.2 (.inl rfl)) ?_ ?_ ⟨p.one,by unfold D;omega⟩ ?_ ?_ d
  · unfold Q;rw [dual s r (by omega) (by omega)];have :=p.debt;omega
  · intro y q b;have :=p.top _ q.1 b;omega
  · unfold Fork.xs
    rw [popEq (Q:=P) (by intro y l u;exact and_iff_left (by unfold D;omega)),
      Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),
      popSingle (by omega) (by omega) p.one (by intro y l u b;have :=p.top _ b (by omega);omega),
      show 4*a+(k+3)=4*a+k+3 by omega]
    have :=p.left;omega
  have e:=p.right
  rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    pop0 (by intro y l u b;have :=p.top _ b (by omega);omega),Nat.zero_add] at e
  unfold Fork.tail
  rw [popEq (Q:=P) (by intro y l u;apply and_iff_left_of_imp;intro b;have :=p.top _ b (by omega);
                        unfold D;omega)]
  exact e

theorem Block.high (s : Bounds a c k m) (p : Block a c k m L P)
    (l : 3<j) (u : j<m) (v : j>L → j%2=1) (h : P (3*a+(k+j))) :
    Answer a c P (3*a+(k+j)) (3*a+(k+3)) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.lo;have :=p.hi;have :=p.odd
  let Q:=duo a c P (3*a+(k+j)) (3*a+(k+3))
  have t : cut a c P (3*a+(k+j)) (3*a+(k+3)):=⟨p.q _ (by omega),by unfold D;omega⟩
  have cap (x) (b : Q x) (l : 4*a≤x) : x=4*a+1 ∨ 4*a+3≤x ∧ x≤4*a+k+3 := by
    have :=p.top _ b.1.1 l;have :=b.2;unfold D at this;omega
  refine ⟨h,t,Station.loss (P:=Q) (i:=max L j) s ⟨kept s.toSize p.f (by omega) (by omega),
    by omega,by omega,?_,?_,?_,iff_of_true ⟨⟨p.one,by unfold D;omega⟩,by unfold D;omega⟩
      (by by_cases b : j>L <;> omega),cap,?_,?_⟩⟩
  · intro b
    by_cases g : L≤j
    · exact b.1.2 (by unfold D;omega)
    rw [Nat.max_eq_left (by omega)] at b;exact p.gap b.1.1
  · intro z l u;exact ⟨⟨p.run _ (by omega) u,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z l;exact ⟨⟨p.q _ (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · unfold Q duo;rw [dual s t (by omega) (by omega),dual s h (by omega) (by omega)]
    have :=p.debt;by_cases b : j>L <;> omega
  rw [Rim.popAdd _ (j:=4*a+k+3) (by omega) (by omega),
    pop0 (l:=4*a+k+3) (by intro y l u q;exact q.2 (by unfold D;omega)),Nat.add_zero,
    popEq (Q:=P) (by intro y l u;unfold Q;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
  exact p.left

#print axioms Block.middle
#print axioms Block.last
#print axioms Block.high
end Wing
end
end Screen.DuoPass.FifthHigh
