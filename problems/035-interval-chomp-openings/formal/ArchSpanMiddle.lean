import ArchSpanLow
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Plain.onU (s : Data a c k n) (h : Plain a c k P)
    (e : w a k P%2=0 ∨ ∀ y, cut a c P x y → y≤lo a k+a+k)
    (l : hi a<x) (d : x<lo a k+a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨y,r,t,f,j⟩:∃ y,lo a k≤y ∧ y≤hi a ∧ cut a c P x y ∧
      ((y=hi a ∧ w a k P%2=0) ∨ (y=lo a k ∧ ∀ i,cut a c P x i → i≤lo a k+a+k)):=by
    rcases e with b|b
    · exact ⟨_,by omega,Nat.le_refl _,⟨h.full _ (by omega) (Nat.le_refl _),by unfold D;omega⟩,
        .inl ⟨rfl,b⟩⟩
    exact ⟨_,Nat.le_refl _,by omega,⟨h.full _ (Nat.le_refl _) (by omega),by unfold D;omega⟩,
      .inr ⟨rfl,b⟩⟩
  apply retaliate f
  have bd:Bare a c k (cut a c (cut a c P x) y):=by
    refine ⟨shared2 s h.toRoom (by omega) r,?_⟩
    intro i p;have :=p.2;unfold D at this
    rcases j with j|⟨_,b⟩
    · have :=h.bound i p.1.1;unfold endY at this;omega
    have :=b i p.1;omega
  obtain ⟨_,_,e₁,e₂,e₃⟩:=pass s l d p
  obtain ⟨u,v⟩:=lowerStroke s r t f
  have :=h.odd;have :=(h.even s).2.1
  refine (law s bd).mpr (.inl ⟨by omega,by omega,?_⟩)
  rcases j with ⟨rfl,b⟩|⟨rfl,_⟩
  · rw [topV s.toSize f];omega
  unfold w;rw [pop0 (fun _ l d g=>g.2 (by unfold D;omega))]

theorem yCount (s : Data a c k n) (l : lo a k+a≤x) (d : x<endY a k) (p : P x) :
    (x<hi a+a → w a k (cut a c P x)+1=w a k P ∧ high a k (cut a c P x)=high a k P) ∧
    (hi a+a≤x → w a k (cut a c P x)=w a k P ∧ high a k (cut a c P x)+1=high a k P) := by
  have :=s.ranges;unfold endY at d
  constructor
  · intro g
    refine ⟨(highStroke s l g p).2.2.2.2,?_⟩
    unfold high endY;exact popEq fun _ b v=>and_iff_left (by unfold D;omega)
  intro g
  unfold high endY
  exact ⟨(past s g).2.2.2.2,popDrop g d p fun _ b v=>and_congr_right fun _=>by unfold D;omega⟩

theorem Plain.yPair (s : Data a c k n) (h : Plain a c k P)
    (l : lo a k+a≤x) (u : lo a k+a≤y) (e : ¬short a k (duo a c P x y) → aligned a k (duo a c P x y))
    (w₁ : w a k (duo a c P x y)%2=0) (e₁ : high a k (duo a c P x y)%2=0) :
    Opened a c k (duo a c P x y) := by
  have :=s.ranges
  refine ⟨⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,
    fun _ p=>h.bound _ p.1.1,?_,fun _=>by omega⟩,by omega,fun _=>by omega⟩
  · intro i t w;exact (below2 (by omega) (by omega)).mpr (h.full _ t w)
  · unfold mid;rw [keep2 l u];exact h.odd
  by_cases t:short a k (duo a c P x y)
  · exact .inl t
  have d:=h.exit.resolve_left (fun z=>t fun _ q=>z _ q.1.1)
  obtain ⟨i,r,q,p⟩:=d.1
  exact .inr ⟨⟨i,r,q,(below2 (by omega) (by omega)).mpr p⟩,e t⟩
#print axioms Plain.onU
#print axioms Plain.yPair
end Span
end
end Current.Wide.Arch

