import ArchSpanCrown
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Crown.toProng (s : Data a c k n) (h : Crown a c k P)
    (l : lo a k+a≤x) (r : x<hi a+a) (p : P x)
    (endBit : cut a c P x (hi a-1+a))
    (t : First a k (cut a c P x) i) (e : i%2≠0) :
    Answer a c P x (hi a-1) := by
  have :=s.ranges;have :=t.high;have :=t.low
  have f:=h.plain s
  have y:cut a c P x (hi a-1):=⟨f.full _ (by omega) (by omega),by unfold D;omega⟩
  refine ⟨p,y,?_⟩
  have w₀:=h.count
  obtain ⟨t₁,v₁,_,u₁,w₁⟩:=highStroke s l r p
  obtain ⟨b,z,j,m⟩:=takeV s.toSize (by omega : lo a k≤hi a-1) (by omega) y
  rw [ite_eq_right (by omega)] at m
  have w₂:w a k (duo a c P x (hi a-1))+1=w a k (cut a c P x):=by
    apply popDrop (by omega) (by omega) endBit;intro u l d
    exact and_congr_right fun _=>by unfold D;omega
  have r':i<hi a-1:=by
    apply Nat.lt_of_not_ge;intro v
    have q:w a k (cut a c P x)=1:=by
      apply popSingle (by omega) (by omega) t.on
      intro j l d p
      by_cases u:j-a<i
      · have d:=t.left (j-a) (by omega) u
        rw [Nat.sub_add_cancel (by omega)] at d;contradiction
      omega
    omega
  have s₁ (j) (l:hi a+a≤j) : duo a c P x (hi a-1) j ↔ j=point a k:=by
    rw [duo_eq,h.endLine _ l]
    unfold Gone D point endY;omega
  have :=(lowerStroke s (by omega) (by omega) y).2
  have :=f.odd
  obtain ⟨_,_,g⟩:=f.even s
  have :=(f.even s).1
  apply Prong.loss (i:=i) s
  refine ⟨shared2 s h.toRoom (by omega) (by omega),b.mpr ⟨t₁.mpr g,by omega⟩,
    fun t=>t.2 (.inl rfl),by unfold duo;omega,by unfold duo;omega,?_,by omega,
    (s₁ _ (by unfold point;omega)).mpr rfl,fun _ l=>(s₁ _ l).mp,by omega,?_⟩
  · intro p;have :=(h.bottom _ (by omega) (by omega)).mp p.1.1;omega
  exact t.remains s.toSize r' (by omega) y
#print axioms Crown.toProng
end Span
end
end Current.Wide.Arch

