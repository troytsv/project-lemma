import UpperPassTipRule
import UpperPassDelete
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

structure Band (a c k m : Nat) (P : Board) : Prop extends Edge a c k m P where
  gap : ∃ i, k≤i ∧ i≤k+4 ∧ ¬P (a+i)
  trio : ∀ i, 1≤i → i≤3 → H a c P i
  pairs : aligned c (H a c P)
  high : P (2*a-1) → High a c P

def burden (a k : Nat) (P : Board) :=
  alarm a k P ∨ (¬P (2*a-1) ∧ Bcount a P%2=1) ∨
    (P (2*a-1) ∧ P (a+k) ∧ P (a+k+1) ∧ Bcount a P%2=0)

theorem Band.neat (s : Band a c k m P) : neat c (H a c P) :=
  ⟨s.pairs,fun _ _ => s.trio 1 (by omega) (by omega)⟩

theorem Band.roof (s : Band a c k m P) (p : P x) :
    x<2*a+k+4 ∨ (3*a+k≤x+m ∧ x<3*a+k+4) := by
  have := s.s.arith
  obtain ⟨i,l,r,n⟩ := s.gap
  have := cutC s.s s.legal n (by omega) p
  omega

theorem Band.take (s : Band a c k m P) (t : slot a k m i x) :
    Band a c k m (cut a c P x) := by
  have := s.s.arith
  have h : a+k≤x ∧ (x≤a+k+4 ∨ 2*a-1=x ∨ 2*a+k-1≤x) := by
    unfold slot left right at t; omega
  have d (j) (u : 1≤j) (v : j<c-2) : H a c (cut a c P x) j ↔ H a c P j := by
    rw [Hcut s.s (by omega) u v,and_iff_left (by omega : x≠2*a+1-c+j)]
  obtain ⟨j,u,v,w⟩ := s.gap
  refine ⟨s.toEdge.take h.1 (by omega),⟨j,u,v,fun p => w p.1⟩,fun j u v =>
    (d j u (by omega)).mpr (s.trio j u v),?_,fun w => (s.high w.1).cut s.s (by omega) (by omega)⟩
  intro j u v p
  rw [d j (by omega) v,d _ (by omega) (by omega),s.pairs j u v p]

theorem Band.zero (s : Band a c k m P) (f : Pass a c) (w : ¬P (2*a-1))
    (o : Bcount a P%2=1) : Win a c P := by
  have := s.s.arith
  apply Play.pick (x:=a) (s.allB 0 (by omega))
  refine f.four (s.legal.cutAt (by omega)) ⟨s.tail,by unfold D; omega⟩ ?_ (fun q => q.2 (.inl rfl)) ?_ ?_ ?_ ?_
  · intro t u; exact ⟨s.allA t u,by unfold D; omega⟩
  · intro t q; have := s.roof q.1
    have d := q.2; unfold D at d; have : t≠2*a-1 := fun e => w (e ▸ q.1)
    omega
  · change Bcount a (cut a c P a)%2=0
    have := Bdrop (a:=a) (c:=c) (Nat.le_refl _) (by omega) (s.allB 0 (by omega))
    omega
  · intro i l r o
    exact iff_of_true ⟨s.allB i (by omega),by unfold D; omega⟩ ⟨s.allB (i+1) (by omega),by unfold D; omega⟩
  exact highEq s.s (P:=P) (Q:=cut a c P a) (by intro i l r; rw [Hcut s.s (by omega) l r,and_iff_left (by omega : a≠2*a+1-c+i)]) (.inl s.pairs)

theorem Band.two (s : Band a c k m P) (l0 : P (a+k)) (l1 : P (a+k+1)) (w : P (2*a-1)) (even : Bcount a P%2=0) :
    ∃ i, k+3≤i ∧ i≤k+4 ∧ ¬P (a+i) := by
  have := s.s.arith
  apply Classical.byContradiction
  intro n
  obtain ⟨i,l,r,q⟩ := s.gap
  have v : i=k+2 := by
    have : ¬k+3≤i := fun b => n ⟨i,b,r,q⟩
    have : i≠k := fun t => q (t.symm ▸ l0)
    have : i≠k+1 := fun t => q (by rw [t,←Nat.add_assoc]; exact l1)
    omega
  have d : Fans.low a (a-1) P+1=a-1 := by
    apply lowMissing (e:=i) (by omega)
    intro j u
    constructor
    · intro x h; exact q (h ▸ x)
    intro y
    by_cases e : j<k
    · exact s.pre j e
    by_cases low : j≤k+1
    · rcases (show j=k ∨ j=k+1 by omega) with rfl|rfl
      · exact l0
      rw [←Nat.add_assoc]; exact l1
    by_cases b : j≤k+4
    · exact Classical.byContradiction fun z => n ⟨j,by omega,by omega,z⟩
    have z := s.high w (j-(k+4)) (by omega) (by omega)
    unfold H at z; rwa [show 2*a+1-c+(j-(k+4))=a+j by omega] at z
  unfold Fans.low at d
  rw [show a+(a-1)=2*a-1 by omega] at d
  unfold Bcount at even; omega

theorem Band.marked (s : Band a c k m P) (f : Pass a c) (h : burden a k P) : Win a c P := by
  have := s.s.arith
  rcases h with q|⟨n,b⟩|⟨w,l,l1,o⟩
  · exact s.fire f q
  · exact s.zero f n b
  obtain ⟨i,u,r,n⟩ := s.two l l1 w o
  let e := k+3-m
  have d : Range k m e := by unfold Range e; omega
  have lo : m<e ∧ e<k := by unfold e; omega
  have y := s.pre e lo.2
  have := Bdrop (a:=a) (c:=c) (by omega) (by omega) y
  apply Play.pick y
  apply Shield.main f (s.hole l d) ⟨w,by unfold D; omega⟩
    ((s.high w).cut s.s (by omega) (.inl (by omega))) (by omega)
  unfold rowD
  rw [pop0 (by
    intro t b u p
    have := cutC s.s s.legal n (by omega) p.1
    have h := p.2; unfold D e at h; omega)]

end
end UpperPass
