import EdgeFifthLineRead
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Line.nm (s : Bounds a c k m) (p : Line a c k m u P)
    (odd : mass a k P (m-2)%2=1) :
    Answer a c P (2*a+(k+m)) (4*a+k+u) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  let R:=Interval.duo a c P (2*a+(k+m)) (4*a+k+u)
  refine ⟨p.f.haveAt _ (by omega) (by omega),⟨p.y,by unfold D;omega⟩,?_⟩
  change Loss a c off R
  have diag (z) (h : z<a) : R (2*a+z) ↔ z≠k+m := by
    simp only [R,Interval.duo,cut,D,p.f.haveAt _ (by omega : 2*a≤2*a+z) (by omega),true_and];omega
  have qrow (z) (h : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 ∧ z≠1 := by
    have ng : P (3*a+z) → z≠1 := by intro t e;subst z;exact p.q1 t
    have g : P (3*a+z) → z≠k+m := by intro t e;subst z;exact p.gap _ (by omega) (by omega) t
    exact ⟨fun v=>⟨v.1.1,ng v.1.1,ng v.1.1⟩,fun v=>by
      have :=g v.1;exact ⟨⟨v.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have cap (z) (w : R z) : z≤4*a :=
    (p.stop z w.1.1).resolve_right fun h=>w.2 (.inl h.symm)
  have eq : mass a k R (m-2)=mass a k P (m-2) := by
    apply massEq
    intro z h
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤z)
    rw [qrow _ (by omega),and_iff_left (by omega : i≠1 ∧ i≠1)]
  refine (Line.read (Q:=R) removeOk s p (by omega) (by omega) (.inl rfl) (by omega)
    ((p.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega))
    cap (offB.mpr fun v=>v.1.2 (by unfold D;omega)) (by unfold Intact;omega) diag qrow
    ?_ ?_ (by intro _;rwa [eq]) (by intro w;contradiction)).mpr rfl
  · intro t ht
    unfold voidV at ht
    obtain rfl : t=7 := by omega
    rw [decide_eq_true (by omega : m≠1),decide_eq_true (by omega : m-1≠1),
      decide_eq_false (by omega : ¬k+m≠k+m)]
    decide
  rw [decide_eq_true (by omega : k+2≠1),decide_eq_true (by omega : k+1≠1)]
  decide

theorem Line.lower (s : Bounds a c k m) (p : Line a c k m u P)
    (odd : mass a k P (m-2)%2=1) (pos : x≤3*a ∨ x=4*a+k+u) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  have g : Room a c (3*a+1) P := by
    refine ⟨p.f.toReady,?_⟩
    intro z b h
    by_cases d : z<3*a
    · exact p.f.haveAt _ b d
    rw [show z=3*a by omega];exact p.q0
  rcases pos with pos|rfl
  · by_cases z : x=3*a
    · subst x;exact (CoastPass.zero s.toSize s.e g (by omega)).reject
    by_cases h : x<2*a
    · intro y;exact g.clear s.toSize (by omega) ⟨x,h,y⟩
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
    by_cases a₀ : t=0
    · subst t;exact (CoastPass.basePair s.toSize s.e p.f).reject
    by_cases b : t=m
    · subst t;exact ((CoastPass.basePair s.toSize s.e p.f).flip (by unfold D;omega)).reject
    by_cases y : t<m
    · exact p.d s (by omega) y
    by_cases v : t≤k
    · exact (plain s.toSize s.e p.f (by omega) v).reject
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤t)
    by_cases e : j≤u
    · exact p.n s (by omega) e
    by_cases l : j<m
    · exact p.tail s (by omega) l
    rw [show j=m by omega]
    exact (p.nm s odd).reject
  exact ((p.nm s odd).flip (by unfold D;omega)).reject
#print axioms Line.lower
end
end Screen.DuoPass.EdgeFifth.Solo
