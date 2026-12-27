import ArchSpanProng
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

structure Crown (a c k : Nat) (P : Pos) : Prop extends Room a c (lo a k) P where
  bottom : ∀ x, lo a k≤x → x<lo a k+a → (P x ↔ x+1<lo a k+a)
  endLine : ∀ x, hi a+a≤x → (P x ↔ hi a+a<x ∧ x<endY a k)
  count : w a k P%2=1
  first : aligned a k P
  form : P (hi a-1+a) ∨ ∃ j, lo a k≤j ∧ j<hi a-1 ∧ j%2=0 ∧
      (∀ i, lo a k≤i → i<hi a → (P (i+a) ↔ j≤i ∧ i<hi a-1))

theorem Crown.size (s : Data a c k n) (h : Crown a c k P) :
    mid a k P=k ∧ high a k P=k := by
  have :=s.ranges
  unfold mid high
  constructor
  · rw [blockCount (Nat.le_refl _) (by omega : lo a k+a-1≤lo a k+a)
      (fun i l d=>by rw [h.bottom _ (by omega) d];omega)];omega
  rw [blockCount (by omega : hi a+a≤hi a+a+1) (Nat.le_refl _)
    (fun i l d=>by rw [h.endLine _ l];omega)]
  unfold endY;omega

theorem Crown.plain (s : Data a c k n) (h : Crown a c k P) :
    Plain a c k P := by
  have :=s.ranges
  refine ⟨h.toRoom,?_,by rw [(h.size s).1];omega,?_,.inr ⟨?_,h.first⟩,fun _=>h.first⟩
  · intro i l u;exact (h.bottom i l (by omega)).mpr (by omega)
  · intro i p;by_cases l:i<hi a+a
    · unfold endY;omega
    exact ((h.endLine i (by omega)).mp p).2
  exact ⟨hi a+1,by omega,by omega,(h.bottom _ (by omega) (by omega)).mpr (by omega)⟩

theorem Crown.onU (s : Data a c k n) (h : Crown a c k P)
    (l : hi a<x) (d : x<lo a k+a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges
  have :=(h.bottom _ (by omega) d).mp p
  by_cases r:x≤lo a k+k+1
  · apply (h.plain s).onU s _ l d p
    right
    intro i q;by_cases t:i<hi a+a
    · omega
    have :=(h.endLine _ (by omega)).mp q.1;unfold endY at this
    have :=q.2;unfold D at this;omega
  let y:=hi a+2
  have :y=hi a+2:=rfl
  have q:cut a c P x y:=⟨(h.bottom _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
  apply retaliate q
  obtain ⟨_,_,_,b₁,c₁⟩:=pass s l d p
  obtain ⟨_,_,_,b₂,c₂⟩:=pass s (by omega) (by omega) q
  have pos (i) (z:hi a+a≤i) : duo a c P x y i ↔ i=hi a+a+1:=by
    rw [duo_eq,h.endLine i z];unfold Gone D endY;omega
  have w₁:w a k (duo a c P x y)%2=1:=by unfold duo;rw [c₂,c₁,h.count]
  have g:high a k (duo a c P x y)=1:=by
    unfold high
    exact popSingle (by omega) (by unfold endY;omega)
      ((pos _ (by omega)).mpr rfl) (fun _ l _ q=>(pos _ l).mp q)
  have e:short a k (duo a c P x y):=by
    intro i p;by_cases b:i<hi a+a
    · omega
    have :=(pos _ (by omega)).mp p;omega
  have once:=h.plain s
  apply Opened.loss s
  refine ⟨⟨shared2 s h.toRoom (by omega) (by omega),?_,?_,?_,.inl e,?_⟩,by omega,fun _=>e⟩
  · intro i u v;exact (below2 (by omega) (by omega)).mpr (once.full _ u v)
  · have :=once.odd;unfold duo;omega
  · exact fun _ pp=>once.bound _ pp.1.1
  intro _ i t
  apply h.first i
  refine ⟨t.low,t.high,t.on.1.1,?_⟩
  intro j u v p
  have :=t.high
  exact t.left _ u v ((duo_eq ..).mpr ⟨p,by unfold Gone D;omega⟩)
#print axioms Crown.onU
end Span
end
end Current.Wide.Arch

