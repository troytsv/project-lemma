import ArchTideSlice
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem Deep.rightStep (s : Size a c k n) (o : n%2=1) (w : n+4≤k)
    (v : Portable a c k n) (h : Deep a c k n P)
    (l : 1≤j) (r : j<n) (e : t=if j=n-1 then k-1 else k) :
    Answer a c P (2*a+k+j) (2*a+t) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  have d : k-1≤t ∧ t≤k:=by split at e <;>omega
  refine ⟨h.row _ (by omega) (by omega),⟨h.row _ (by omega) (by omega),by unfold D;omega⟩,
    v ((h.toReady.keep s (by omega)).keep s (by omega)) ?_ ?_⟩
  · intro i p
    have :=h.bound _ p.1.1;have :=p.2;unfold D at this;omega
  intro u m b g
  obtain ⟨x,y,z⟩:=h.side s l r (by omega) d.1 d.2
  rw [y]
  by_cases t₀:j=n-1
  · rw [ite_eq_left t₀] at e;subst t
    rw [gapRun b w (by rw [z k (by omega) (by omega),ite_eq_right (by omega),ite_eq_right (by omega)])
      (by rw [z (k-1) (by omega) (by omega),ite_eq_right (by omega),ite_eq_left rfl])
      (by intro i l u;rw [z i l (by omega),ite_eq_left u])]
    apply twoGap
    · rw [x _ (by omega) (by omega),ite_eq_left (by omega)]
    · rw [x _ (by omega) (by omega),ite_eq_left (by omega)]
    intro i l u
    rw [x _ l (by omega),ite_eq_right (by omega)]
  rw [ite_eq_right t₀] at e;subst t
  rw [single u (j:=k) (by omega) (by omega)
    (by rw [z _ (by omega) (by omega),ite_eq_right (by omega),ite_eq_left rfl]) (by omega)
    (by intro i l u;rw [z i l (by omega),ite_eq_left u]) (by intros;omega)]
  apply oneGap m l (by omega)
  · rw [x _ l (by omega),ite_eq_left (.inl rfl)]
  · rw [x _ (by omega) (by omega),ite_eq_left (by omega)]
  intro i l u d
  rw [x _ l (by omega),ite_eq_right (by omega)]

theorem Deep.zero (s : Size a c k n) (o : n%2=1) (h : Deep a c k n P) :
    Answer a c P (3*a) (a+1) := by
  have :=s.sum;have :=s.offset;have :=s.odd;have :=s.big
  let Q:=cut a c P (3*a)
  have e (y) (l:2*a≤y) (r:y+1<3*a) : Q y:=⟨h.row y l r,by unfold D;omega⟩
  have z : ¬Q (3*a):=fun p=>p.2 (.inl rfl)
  refine ⟨h.allQ _ (by omega) (by omega),generator s (P:=Q) (i:=1)
    (h.toReady.keep s (by omega)) (d:=false) (e:=false) ?_ ?_ ?_ (by rw [bit0 z];decide)⟩
  · intro y l r _ t
    have w:y=2*a:=Nat.le_antisymm (Nat.le_of_not_gt fun v=>t _ (Nat.le_refl _) v
      (e _ (by omega) (by omega))) l
    simp;omega
  · intro y l r p t
    have g:y≠3*a-1:=fun u=>h.hole (u ▸ p.1)
    have w:y=3*a-2:=by
      by_cases d:y<3*a-2
      · exact False.elim (t _ d (by omega) (e _ (by omega) (by omega)))
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Rim.popAdd _ (by omega : 2*a+k+(1+1)≤3*a-1) (by omega : 3*a-1≤3*a),
      pop0 (l:=3*a-1) (r:=3*a) (by intro i l g p;apply h.hole;rw [show 3*a-1=i by omega];exact p.1),
      popfull (by intro y l g;exact e y (by omega) (by omega))]
    omega
  · rw [popfull (by intro y l g;exact e y (by omega) (by omega))]
    simp
  rw [pop0 (by intros;omega)];rfl
#print axioms Deep.rightStep
#print axioms Deep.zero
end Tide
end
end Current.Wide.Arch

