import ArchSpanEchoDock
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Echo.middle (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q)
    (l : hi a+a<y) (r : y<lo a k+a+k) : Answer a c Q y (lo a k+a-1) := by
  have :=s.ranges
  let i:=lo a k+a-1
  have e:i=lo a k+a-1:=rfl
  have u:i+a=endY a k:=by unfold endY;omega
  let R:=duo a c Q y i
  have v (j) (a₁:lo a k≤j) (a₂:j<endY a k) :
      R j ↔ j≠lo a k+a+k ∧ j≠y ∧ j≠i := by
    unfold R;unfold endY at *
    rw [duo_eq,f.zone s g a₁ (by omega)];unfold Gone D;omega
  have w₁:w a k R=hi a+a-(lo a k+a):=popfull fun j t w=>by
    rw [v j (by omega) (by unfold endY;omega)];omega
  have h₁:high a k R+1=pop Q (hi a+a) (endY a k):=by
    apply popDrop (by omega : hi a+a≤y) (by unfold endY;omega) (f.haveAt _ (by omega) r)
    intro j t w;rw [v _ (by omega) w,f.zone s g (by omega) (by unfold endY at w;omega)];omega
  have h₂:pop Q (hi a+a) (endY a k)+1=endY a k-(hi a+a):=
    cutCount (Nat.le_refl _) (Nat.le_refl _) (by omega : hi a+a≤lo a k+a+k) (by unfold endY;omega)
      (fun j t w=>by rw [f.zone s g (by omega) (by unfold endY at w;omega)];omega)
  refine f.toRoom.pairOn (by omega) r (by omega) (by omega) (by unfold D;omega) ?_
  apply openY (i:=i) s (shared2 s (f.floor s) (by omega) (by omega)) (by omega) (by omega)
  · intro j t w
    change R j ↔ _
    rw [v _ t (by omega)];omega
  · intro j p;have :=p.2;unfold D at *
    by_cases z:lo a k+2*a+k≤j
    · have :=f.top _ z p.1.1;omega
    omega
  · exact (v _ (by omega) (by omega)).mpr (by omega)
  · change w a k R%2=high a k R%2
    omega
  change w a k R%2=1 → _
  omega

theorem Echo.loss (s : Data a c k n) (g : Complete a c k P) (f : Echo a c k P Q) : Loss a c off Q := by
  have :=s.ranges;obtain ⟨v,_⟩:=supply s g
  apply Span.defend (b:=lo a k+3*a+k) (F:=Echo a c k P) _ _ f
  · intro W t x p;by_cases h:lo a k+2*a+k≤x
    · exact (t.top x h p).2
    omega
  intro W t ih x p
  by_cases l:x<lo a k
  · exact quiet s (t.floor s) (fun m=>m.1 (t.haveAt _ (by omega) (by omega))) l
  by_cases d:x<lo a k+a
  · exact t.blockX s g (by omega) d
  by_cases h:lo a k+2*a+k≤x
  · exact t.upper s h p ih
  by_cases b:x<lo a k+2*a
  · by_cases j:x≤hi a+a ∨ lo a k+a+k<x
    · obtain ⟨i,u,w,a₁⟩:=sideY s g (by omega) b j
      exact t.copy s u w (by omega) a₁
    have :=(t.low x (by omega)).mp p
    exact (t.middle s g (by omega) (by omega)).reject
  by_cases e:x=lo a k+2*a
  · subst x;exact t.copy s (by omega) (by omega) (by omega) (firstZ s g (by omega))
  by_cases r:x=lo a k+2*a+k-1
  · subst x
    exact ((t.zTurn s g (i:=lo a k+k+2) (by omega) (by omega) (by omega)).flip (by unfold D;omega)).reject
  obtain ⟨_,u,_,w,a₁⟩:=highZ s g (by omega : lo a k+2*a<x) (by unfold endZ;omega)
  exact t.copy s u (w (by omega)) (by omega) a₁
#print axioms Echo.loss
end Span
end
end Current.Wide.Arch

