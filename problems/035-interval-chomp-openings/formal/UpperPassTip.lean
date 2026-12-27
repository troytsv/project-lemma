import UpperPassEdgeB
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def midC (a k : Nat) (P : Board) := pop P (2*a+k+1) (3*a)
def EvenTip (a k : Nat) (P : Board) :=
  ¬alarm a k P ∧ midC a k P%2=0 ∧ rowD a P%2=0

structure Tip (a c k m : Nat) (P : Board) : Prop extends Edge a c k m P where
  bs : ∀ t, a≤t → t<2*a-1 → P t
  gone : ¬P (2*a-1)

theorem Tip.roof (s : Tip a c k m P) (q : P x) :
    x<3*a-1 ∨ 3*a+k+3≤x ∧ x<4*a-1 := by
  have := s.s.arith
  have := cutC s.s s.legal (e:=a-1) (by rw [show a+(a-1)=2*a-1 by omega]; exact s.gone) (by omega) q
  omega

theorem Tip.live (s : Tip a c k m P) : High a c P := by
  have := s.s.arith
  exact fun i d e => s.bs _ (by omega) (by omega)

theorem Tip.bump (s : Tip a c k m P) : Bcount a P%2=0 := by
  have := s.s.arith
  unfold Bcount; rw [popfull s.bs]; omega

theorem Tip.back (s : Tip a c k m P) (f : Pass a c) (l : m≤i) (r : i≤k+4) :
    Lose a c (duo a c P a (a+i)) := by
  have := s.s.arith
  exact toFour f s.toBase s.gone s.toBase.whole l (by omega) (s.bs _ (by omega) (by omega)) (.inl r)
    s.bump (.inl ((s.live.cut s.s (x:=a+i) (by omega) (.inl (by omega))).aligned s.s))

theorem Tip.stray (s : Tip a c k m P) (f : Pass a c) (l : 1≤i) (r : i<c-2) :
    Win a c (cut a c P (2*a+1-c+i)) := by
  have := s.s.arith
  let e := k+3-m
  have ez : Range k m e := by unfold Range e; omega
  have l' : m<e ∧ e<k := by unfold e; omega
  have q := s.pre e l'.2
  have p := s.live i l r
  let x := 2*a+1-c+i
  have t : a+k+4<x ∧ x<2*a-1 := by unfold x; omega
  have y := survives (a:=a) (c:=c) (x:=x) q (by omega) (by omega)
  have d := Bdrop (a:=a) (c:=c) (x:=x) (by omega) t.2 p
  have d' := Bdrop (a:=a) (c:=c) (by omega) (by omega) y
  unfold x at d d'
  have := s.bump
  have g := s.toEdge.take (x:=x) (by omega) (.inl (by omega))
  exact .pick y (boundLoss f ⟨g.hole ⟨s.bs _ (by omega) (by omega),by unfold D; omega⟩ ez,
    fun t => s.gone t.1.1,by omega,Cap.central s.s (by omega) (.inl (by omega))
      (capCut s.s l (startCap s.s s.live l r))⟩)

theorem Tip.external (s : Tip a c k m P) (f : Pass a c) (w : ¬alarm a k P)
    (p : P x) (u : x<2*a+k-1) : Win a c (cut a c P x) := by
  have := s.s.arith
  rcases s.legal.1 _ p with l|h
  · exact replyA f s.toBase (s.live.ready s.s) (s.test.mpr w) l
  by_cases t : x=a-1
  · subst x; exact tailOut f s.toBase
  by_cases high : 2*a≤x
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    exact s.earlyC f (by omega)
  by_cases z : x=a
  · subst x; exact .pick ⟨s.bs (a+m) (by omega) (by omega),by unfold D; omega⟩ (s.back f (by omega) (by omega))
  have n : x≠2*a-1 := fun e => s.gone (e ▸ p)
  by_cases v : a+k+4<x
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
    exact s.stray f (by omega) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
  by_cases b : m≤i
  · apply Play.pick (x:=a) ⟨s.allB 0 (by omega),by unfold D; omega⟩
    change Lose a c (duo a c P (a+i) a)
    rw [swapped]
    exact s.back f b (by omega)
  exact s.smallB f (by omega) (by omega) w (fun h => by have := h.2.1; omega)

theorem Tip.take (s : Tip a c k m P) (l : 2*a+k-1≤x) :
    Tip a c k m (cut a c P x) := by
  have := s.s.arith
  exact ⟨s.toEdge.take (by omega) (.inr l),fun t u v => ⟨s.bs t u v,by unfold D; omega⟩,
    fun h => s.gone h.1⟩

theorem Tip.noAlarm (s : Tip a c k m P) :
    ¬alarm a k P ↔ pop P (2*a+k-1) (2*a+k+1)%2=0 := by
  have := s.s.arith
  have b := s.bs (a+k) (by omega) (by omega)
  have e : pop P (a+k) (a+k+2)=2 := by
    rw [popfull (fun t l r => s.bs _ (by omega) (by omega))]
    omega
  unfold alarm
  rw [and_iff_right b,e]
  omega

end
end UpperPass
