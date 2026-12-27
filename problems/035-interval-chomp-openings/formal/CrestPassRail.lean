import CrestPassFifthTips
import CoastPassUniversal
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000

open Current.Wide.Arch.CrestPass
open Screen.Coast

def hs (a : Nat) (P : Board) := pop (hole a P) 1 (a+1)
def ys (a k : Nat) (P : Board) := pop P (4*a+k+1) (5*a)

structure Rail (a c k : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  tip : P (4*a+1)
  top : ∀ x, P x → 4*a≤x → x=4*a+1 ∨ (4*a+k<x ∧ x<5*a)

theorem Rail.link (s : Bounds a c k m) (h : Rail a c k P) (p : P x)
    (_l : 4*a+k<x) (_u : x<5*a) (_j : 1≤i) (_v : i<a)
    (z : 3*a+i+a≤x) (d : x+c≤3*a+i+2*a) : P (3*a+i) := by
  obtain ⟨r,t⟩:=(Gap.physicalD s.region).mp (show D a c (3*a+i) x by unfold D;omega)
  exact h.f.ok.2 _ p _ (fullAfter s.region (by omega : 2*a≤3*a) i) r t

theorem Rail.middle (s : Bounds a c k m) (h : Rail a c k P) (p : P x)
    (l : 4*a+k<x) (u : x<5*a) (j : m<i) (v : i≤k) : P (3*a+i) := by
  have :=s.offset;have :=s.sum
  exact h.link s p l u (by omega) (by omega) (by omega) (by omega)

theorem Rail.trim (s : Bounds a c k m) (h : Rail a c k P)
    (l : 3*a+2≤x) (_u : x<5*a) (f : x<4*a ∨ 4*a+k<x) :
    Rail a c k (Interval.cut a c P x) := by
  have :=s.offset;have :=s.sum;have :=s.w
  refine ⟨⟨h.f.toReady.keep s.toSize (by omega),fun t l g=>⟨h.f.haveAt t l g,by unfold D;omega⟩⟩,
    ⟨h.q0,by unfold D;omega⟩,⟨h.q1,by unfold D;omega⟩,⟨h.tip,by unfold D;omega⟩,
    fun t p l=>h.top _ p.1 l⟩

theorem Rail.holes (s : Bounds a c k m) (_h : Rail a c k P)
    (l : 1≤i) (u : i<a) (p : P (3*a+i)) : hs a (cut a c P (3*a+i)) = hs a P+1 := by
  have :=s.offset;have :=s.sum;have :=s.l
  have d := popDrop (P:=hole a (cut a c P (3*a+i))) (Q:=hole a P) l
    (show i<a+1 by omega) (fun r=>r.2 (.inl rfl)) (by
      intro j l v
      unfold CrestPass.hole cut D
      by_cases b : j=i
      · subst j;simp [p]
      rw [and_iff_left (by omega : ¬(3*a+i=3*a+j ∨
        (3*a+i+a≤3*a+j ∧ 3*a+j+c≤3*a+i+2*a) ∨ 3*a+i+2*a≤3*a+j)),and_iff_left b])
  exact d.symm

theorem extra {P : Board}
    (l : 4*a<x) : hs a (cut a c P x) = hs a P := by
  apply popEq
  intro j u v
  unfold CrestPass.hole cut D
  exact not_congr (and_iff_left (by omega))

theorem leftTail (s : Bounds a c k m) (P : Board) (j : 1≤i) (u : i≤m) :
    ys a k (cut a c P (3*a+i)) = pop P (4*a+k+i+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.w
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),pop0 (by
    intro t l u p;exact p.2 (by unfold D;omega)),Nat.zero_add]
  apply popEq
  intro t l u;exact and_iff_left (by unfold D;omega)

#print axioms Rail.holes
#print axioms leftTail

end
end Screen.DuoPass.FifthHigh
