import CrestPassShadeLoop
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
set_option maxRecDepth 5000
namespace Shade
open Lake (Context blank takeOne takeTwo stepAt Glyph Ripple Line rightLine sideLine darkLine glyph)
variable {h n t j : Nat}


variable {Q : Board}
variable (s : Bounds a c k m) (B : State a c k m h r b Q P)
include s B

theorem State.zero : Answer a c P (3*a) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=s.odd
  let R:=cut a c P (3*a)
  have row (x) (l : 2*a≤x) (u : x<3*a) : R x ↔ x≤2*a+k+r := by
    unfold R cut;rw [B.d _ l u];unfold D;omega
  have g : ¬R (3*a):=fun p=>p.2 (.inl rfl)
  refine ⟨(B.q 0 (by omega)).mpr B.run.zero,Relay.generator s.toSize (B.f.keep s.toSize (by omega))
    (d:=false) (e:=false) ?_ ?_ ?_ (by rw [bit0 g];decide)⟩
  · intro y l _ _ w
    have v : y=2*a:=Nat.le_antisymm (Nat.le_of_not_gt fun t=>
      w _ (Nat.le_refl _) t ((row _ (by omega) (by omega)).mpr (by omega))) l
    simp;omega
  · intro y l u p w
    have v : y=2*a+k+r := Nat.le_antisymm ((row _ (by omega) u).mp p) (Nat.le_of_not_gt fun t=>
      w _ t (by omega) ((row _ (by omega) (by omega)).mpr (by omega)))
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Rim.popAdd _ (j:=2*a+k+r+1) (by omega) (by omega),
      pop0 (l:=2*a+k+r+1) (by intro i l v p;have :=(row _ (by omega) v).mp p;omega),
      popfull (by intro i l v;exact (row _ (by omega) (by omega)).mpr (by omega))]
    omega
  · rw [popfull (by intro i l v;exact (row _ (by omega) (by omega)).mpr (by omega))];simp
  rw [pop0 (by intros;omega)]
  rfl

theorem State.loss : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction eqc : count P (5*a) using Nat.strongRecOn generalizing P Q r with
  | ind v ih =>
    have :=B.run.lo;have :=B.bw;have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    have back (y j) {U : Board} (u : cut a c P x y) (e : State a c k m h j b U (duo a c P x y)) : False := by
      have l : x<5*a := by
        by_cases b : 4*a≤x
        · have :=B.cap _ p b;omega
        omega
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) l
      exact (Interval.recursion.mp d).2 ⟨_,u,ih _ (eqc ▸ dec) e rfl⟩
    by_cases a₀ : 4*a≤x
    · obtain ⟨y,u,z⟩:=State.twice s B a₀ p
      exact back _ _ u z
    by_cases a₁ : ∃ y, P y ∧ 4*a≤y ∧ ¬D a c x y
    case neg =>
      exact State.clear s B (by omega) (fun y p l=>Classical.byContradiction (fun v=>a₁ ⟨y,p,l,v⟩)) ⟨p,d⟩
    obtain ⟨y,q,l,u⟩:=a₁
    have :=B.cap _ q l
    unfold D at u
    by_cases a₂ : x<3*a
    · have z:=(B.d _ (by omega) a₂).mp p
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
      by_cases z : i<r
      · exact (State.wallReply s B (by omega) z p).reject ⟨p,d⟩
      have : i=r:=by omega
      subst i
      by_cases i : r=h
      · exact (State.central s B (t:=0) p (.inr (.inr ⟨rfl,i⟩))).reject ⟨p,d⟩
      have j:=State.shift s B (by omega)
      exact back _ _ j.1 j.2
    by_cases z : x=3*a
    · subst x;exact (State.zero s B).reject ⟨p,d⟩
    by_cases z : x≤3*a+k
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      have v:=(B.q _ (by omega)).mp p
      have i2 : 2≤i := by
        apply Nat.le_of_not_gt;intro h
        exact B.run.one (by rwa [show i=1 by omega] at v)
      by_cases u : i<b
      · obtain ⟨y,U,z,g⟩:=State.twin s B i2 u p
        exact back _ _ z g
      by_cases t : P (3*a+k+r)
      · exact (State.edgeReply s B (by omega) (by omega) p t).reject ⟨p,d⟩
      exact (State.central s B (t:=i) p (.inl ⟨rfl,by omega,by omega,(B.run.hi _ (by omega)).mp v,t⟩)).reject ⟨p,d⟩
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a+k≤x)
    have v : i≤r:=Nat.le_of_not_gt fun w=>B.top _ w (by omega) p
    have n : i≠h:=by intro e;subst i;exact B.wave.miss p
    by_cases t : i<h
    · exact (State.central s B (t:=i) p (.inr (.inl ⟨rfl,by omega⟩))).reject ⟨p,d⟩
    obtain ⟨y,w,e⟩:=State.together s B (by omega) v p
    exact back _ _ w e

#print axioms State.loss


end Shade
end
end Screen.DuoPass.FifthHigh

