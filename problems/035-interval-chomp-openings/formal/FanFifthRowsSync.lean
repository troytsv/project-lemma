import FanFifthRowsBoard
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead
theorem sync (s : Bounds a c k m) (g : Layer a c k m P)
    (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2))
    (same : P (4*a) ↔ P (3*a+(k+m))) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction w : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases ym : P (4*a+(k+m))
    case neg => exact pairedCore s g q1 same ym
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases lo : x≤3*a
    · exact g.floor s q1 same lo ⟨p,r⟩
    by_cases hi : 4*a<x
    · obtain ⟨z,pz,h,low⟩:=g.above s hi p
      have dec := size_down (Q:=duo a c P x z) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (g.cap x p hi).2
      exact (Interval.recursion.mp r).2 ⟨z,pz,ih _ (w ▸ dec) (P:=duo a c P x z) h
        (fun u=>q1 u.1.1) (fun u=>q2 u.1.1)
        (by rw [low _ (by omega),low _ (by omega)];exact same) rfl⟩
    by_cases mid : x<4*a-1
    · exact g.table s (by omega) (by omega) (.inr ⟨mid,same⟩) ⟨p,r⟩
    by_cases last : x=4*a
    · subst x
      have hv :=Narrow.toggle (a:=a) (by omega) (by omega) p c
      have :=g.h
      refine strike (P:=cut a c P (4*a)) s ⟨g.f.toReady.keep s.toSize (by omega),
        fun z e w=>⟨g.f.haveAt _ e w,by unfold D;omega⟩⟩ ⟨g.q0,by unfold D;omega⟩
        (fun t=>q1 t.1) (fun i a b=>⟨g.mid _ a b,by unfold D;omega⟩) ?_
        (by omega) ⟨ym,by unfold D;omega⟩ ⟨2,by omega,by omega,fun p=>q2 p.1⟩ r
      intro z v l;have :=g.cap z v.1;have :=v.2;unfold D at this;omega
    obtain ⟨L,l,u,d,after⟩:=lastWith (B:=CrestPass.hole a P) (by omega : 2≤m) q2
    have top (y) (v : P y) (h : 4*a<y) : 4*a+k+L<y ∧ y<5*a := by
      have :=g.cap y v h
      exact ⟨Nat.lt_of_not_ge fun t=>d (ZeroRead.below s g.f v (by unfold D;omega) (by omega)),by omega⟩
    obtain ⟨y,l',u',q,d'⟩:=popOther (by omega) (by omega) ym g.ev
    have :=top _ q (by omega)
    let b:=L+L%2
    have lb : L≤b:=by unfold b;omega
    have ub : b≤m-2:=by unfold b;omega
    have eb : b%2=0:=by unfold b;omega
    have h (z) (a' : 1≤z) (b' : z≤m) : P (3*a+(k+z)) :=
      ZeroRead.below s g.f ym (by unfold D;omega) (by omega)
    have h₀ :=same.mpr (h m (by omega) (by omega))
    have ev:=g.h
    rw [Rim.popAdd _ (j:=m+1) (by omega) (by omega),pop0 (l:=m+1) (by
      intro z l u e
      by_cases b : z≤k
      · exact e (g.mid _ (by omega) b)
      by_cases w : z=a
      · subst z;exact e (by rw [show 3*a+a=4*a by omega];exact h₀)
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤z)
      exact e (h _ (by omega) (by omega)))] at ev
    refine (Interval.recursion.mp r).2 ⟨_,⟨h b (by omega) (by omega),by unfold D;omega⟩,
      Torch.board (P:=duo a c P x (3*a+(k+b))) s (by omega) ub eb (holdDuo s g.f (by omega) (by omega))
      ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
      (fun z=>q1 z.1.1) (fun z=>q2 z.1.1) ?_ ?_
      ⟨⟨h₀,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_⟩
    · intro z l u
      exact ⟨⟨if h:m<z then g.mid z h u else Classical.byContradiction (after z (by omega) (by omega)),
        by unfold D;omega⟩,by unfold D;omega⟩
    · intro z l u;rw [duo_eq,and_iff_right (h _ l u)];unfold Gone D;omega
    · intro z p;apply Nat.le_of_not_gt;intro d
      have :=top _ p.1.1 d;have : b≤L+1:=by unfold b;omega
      exact p.2 (by unfold D;omega)
    rw [popEq (Q:=CrestPass.hole a P) (by
      intro z l u;rw [CrestPass.hole,duo_eq];exact not_congr (and_iff_left (by unfold Gone D;omega)))]
    exact ev

#print axioms sync
end
end Screen.DuoPass.FanFifth
