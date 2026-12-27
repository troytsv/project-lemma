import ArchSpanSingle
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

structure Notch (a c k : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  allX : ∀ i, lo a k≤i → i<lo a k+a → (P i ↔ i≠lo a k+2)
  allY : ∀ i, lo a k+a≤i → (P i ↔ i<lo a k+a+2 ∨
    (lo a k+a+k+3≤i ∧ i<lo a k+2*a) ∨ i=lo a k+2*a+1)

theorem Notch.stats (s : Data a c k n) (h : Notch a c k P) :
    left a k P%2=0 ∧ v a k P%2=1 ∧ mid a k P=k+1 ∧ w a k P=2 ∧ P (hi a) := by
  have :=s.ranges
  have j:=cutCount (P:=P) (Nat.le_refl (lo a k)) (Nat.le_refl (hi a))
    (by omega : lo a k≤lo a k+2) (by omega)
    (fun i u r=>by rw [h.allX i u (by omega)];omega)
  have e:= (h.allX (hi a) (by omega) (by omega)).mpr (by omega)
  have u:mid a k P=k+1:=by
    unfold mid;rw [popfull (fun i l d=>(h.allX _ (by omega) d).mpr (by omega))];omega
  have b:=bandCount (P:=P) (Nat.le_refl (lo a k))
    (by omega : lo a k≤lo a k+2) (by omega) (fun i l d=>by rw [h.allY _ (by omega)];omega)
  unfold left v;rw [bit1 e];exact ⟨by omega,by omega,u,by omega,e⟩

theorem Notch.join (s : Data a c k n) (h : Notch a c k P)
    (q : (x=lo a k+1 ∧ i=lo a k) ∨ (x=lo a k+a ∧ i=lo a k+1)) :
    Answer a c P x (hi a) := by
  have :=s.ranges
  have b:P x:=by
    rcases q with q|q
    · exact (h.allX _ (by omega) (by omega)).mpr (by omega)
    exact (h.allY _ (by omega)).mpr (by omega)
  obtain ⟨v₀,v₁,u₀,y₀,t⟩:=h.stats s
  have u:cut a c P x (hi a):=⟨t,by unfold D;omega⟩
  refine ⟨b,u,?_⟩
  have y (j) (l:lo a k+a≤j) :
      duo a c P x (hi a) j ↔ j=i+a ∨ j+1=lo a k+2*a := by
    rw [duo_eq,h.allY _ l];unfold Gone D;omega
  have d:mid a k (duo a c P x (hi a))=mid a k P:=by
    apply popEq;intro j l d;rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
  have m:v a k (duo a c P x (hi a))=v a k (cut a c P x):=by
    apply popEq;intro j l d;exact and_iff_left (by unfold D;omega)
  apply Last.loss (i:=i) s
  refine ⟨shared2 s h.toRoom (by omega) (by omega),fun t=>t.2 (.inl rfl),
    by omega,by omega,?_,⟨by omega,by omega,(y _ (by omega)).mpr (.inl rfl),?_⟩,
    fun j l=> (y _ l).mp,(y _ (by omega)).mpr (.inr (by omega))⟩
  · rcases q with q|q
    · have f:=(takeV s.toSize (by omega : lo a k≤x) (by omega) b).2.2.2
      rw [ite_eq_right (by omega)] at f;omega
    have :=(highStroke s (by omega) (by omega) b).2.1;omega
  intro j l d p;have :=(y (j+a) (by omega)).mp p;omega
#print axioms Notch.join
end Span
end
end Current.Wide.Arch

