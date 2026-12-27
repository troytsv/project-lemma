import ArchRoom
import ArchCapeDefs
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem generator (s : Size a c k n) (h : Ready a c P) {d e : Bool}
    (l : Low P (2*a) (2*a+(n+1)) d) (g : High P (2*a+k+1) (3*a) e)
    (p : Possible a k n P 0 i true false)
    (m : (d.toNat+e.toNat+bit P (3*a))%2=0) : goodAt a c off P (a+i) := by
  have :=p.2.1;have :=s.wide;have :=s.sum;have :=s.offset
  unfold goodAt
  rw [and_iff_right (h.gen _ (by omega) (by omega)),←CheckTail.transfer s.region,
      Gap.missing s.region (closedCut h.ok s.region _) ⟨a+i,by omega,by omega,fun y=>y.2 (.inl rfl)⟩,
      alarmAt s h l g (by omega)]
  exact ⟨p,m⟩

theorem top (s : Size a c k n) (o : n%2=1) (p : P (2*a+k+n)) :
    High P (2*a+k+1) (3*a) true := by
  have :=s.offset;have :=s.sum;have :=s.odd
  intro y _ u _ e
  have z : y=2*a+k+n := by
    by_cases h : y<2*a+k+n
    · exact False.elim (e _ h (by omega) p)
    omega
  simp;omega

theorem middle (s : Size a c k n) (o : n%2=1) (h : Ready a c P)
    (z : P (2*a)) (q : P (3*a))
    (u : ∀ y, 2*a+k+2≤y → y<3*a → P y)
    (l : 2*a+k+2≤x) (r : x<2*a+k+n) :
    Answer a c P x (a+1) := by
  have :=s.offset;have :=s.sum;have :=s.odd;have :=s.big
  have b:=u x l (by omega)
  have d : cut a c P x (2*a) := ⟨z,by unfold D;omega⟩
  have f : cut a c P x (3*a) := ⟨q,by unfold D;omega⟩
  have v:=popDrop (Q:=cut a c P x) l (by omega : x<3*a) b (by
    intro y i j; unfold cut D; apply and_congr_right; intro;omega)
  rw [popfull u] at v
  refine ⟨b,generator s (h.keep s (by omega)) (d:=false) ?_
    (top s o ⟨u _ (by omega) (by omega),by unfold D;omega⟩) ?_ (by rw [bit1 f];decide)⟩
  · intro y i j _ e
    have w : y=2*a := by
      by_cases g : 2*a<y
      · exact False.elim (e _ (by omega) g d)
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · simp;omega
  · rw [Nat.add_zero,popSingle (Nat.le_refl _) (by omega : 2*a<2*a+1) d
      (by intro;intros;omega)]
    rfl
  rw [pop0 (by intros;omega)]
  rfl

theorem left (s : Size a c k n) (o : n%2=1) (f : Room a c b P) (r : 3*a<b) :
    Answer a c P (2*a) (a+2) := by
  have :=s.offset;have :=s.sum;have :=s.odd;have :=s.big;have :=s.wide
  let Q:=cut a c P (2*a)
  have y : Q (2*a+1) := ⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  have z : ¬Q (3*a) := fun p=>p.2 (by unfold D;omega)
  have v:=popfull (P:=Q) (l:=2*a+k+(2+1)) (r:=3*a) (by
    intro i l h;exact ⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩)
  refine ⟨f.haveAt _ (by omega) (by omega),generator s (f.toReady.keep s (Nat.le_refl _)) (d:=true) ?_
    (top s o ⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩) ?_ (by rw [bit0 z];decide)⟩
  · intro i l _ p e
    have w : i=2*a+1 := by
      have m:i≠2*a :=fun v=>p.2 (.inl v.symm)
      by_cases g : 2*a+1<i
      · exact False.elim (e _ (by omega) g y)
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [v];simp;omega
  · rw [Nat.add_zero,popSingle (by omega : 2*a≤2*a+1) (by omega : 2*a+1<2*a+2) y
      (by intro i l h p;have m:i≠2*a:=fun v=>p.2 (.inl v.symm);omega)]
    rfl
  rw [pop0 (by intro i l h p;exact p.2 (by unfold D;omega))]
  rfl
#print axioms middle
#print axioms left
end Relay
end
end Current.Wide.Arch

