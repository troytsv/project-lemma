import FanFifthERules
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
open Middle
namespace Ends
namespace Mount
variable (s : Bounds a c k m) (h : Mount a c m i P)
include s h
theorem below (sh : Shear a c k m) (b : Late a c k m) (e : Early a c m)
    (cap : ∀ z,P z → z<6*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd;have :=h.e
  by_cases g:i=m-1
  · obtain ⟨l,r⟩:=Middle.guards s (forkLaw s)
    refine Final.loss s l r ⟨h.f,(h.pts _ (by omega) (by omega)).mpr (by omega),
      (fun p=>by have :=(h.pts _ (by omega) (by omega)).mp p;omega),
      (fun _ l u=>(h.pts _ (by omega) (by omega)).mpr (by omega)),
      (h.pts _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
    · intro z p;by_cases t:z≤4*a
      · omega
      have :=(h.pts _ (by omega) (cap _ p)).mp p;omega
    have :=puncture (P:=P) (j:=4*a+i) (by omega:4*a+3≤4*a+i) (by omega:4*a+i<4*a+m)
      (by intro z l u;rw [h.pts _ (by omega) (by omega)];omega)
    omega
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,w⟩
  by_cases l:x≤4*a
  · by_cases o:x=4*a
    · subst x;exact (h.dwell s).reject ⟨p,w⟩
    exact (h.lens s).front s (forkLaw s) _ (by omega) ⟨p,w⟩
  have v:=cap _ p
  have z:=h.play s sh b e (fun t=>False.elim (g t)) x (by omega) v p (fun _ p=>cap _ p.1.1)
  have :=(h.pts _ (by omega) v).mp p
  refine (Interval.recursion.mp w).2 ⟨_,?_,z⟩
  unfold endMove
  repeat' first | split | omega |
    (solve |
    (refine ⟨(h.pts _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩) |
    (refine ⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩))

theorem high (sh : Shear a c k m) (b : Late a c k m) (e : Early a c m)
    (l:6*a≤x) (u:x≤6*a+1) (t:∀ z,duo a c P x (endMove a m i x) z → z<6*a) :
    Loss a c off (duo a c P x (endMove a m i x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.e
  have n : 6*a≤endMove a m i x := by unfold endMove;repeat' first|omega|split
  refine below (i:=i) s ⟨h.e,after s h.f (by omega) (by omega),?_,fun _ p=>h.top _ p.1.1⟩ sh b e t
  intro z l u;rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
  exact h.pts z l u
#print axioms high
end Mount
end Ends
end
end Screen.DuoPass.FanFifth
