import ArchSpanCrownShort
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Crown.atHigh (s : Data a c k n) (h : Crown a c k P)
    (l : hi a+a≤x) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges
  have f:=h.plain s
  have g:=h.count
  have k₀:=(h.size s).2
  have u:=(yCount s (by omega) (f.bound x p) p).2 l
  obtain ⟨i,t⟩:=pickW g
  have v:First a k (cut a c P x) i:=
    ⟨t.low,t.high,⟨t.on,by have :=t.high;unfold D;omega⟩,fun _ l r p=>t.left _ l r p.1⟩
  obtain ⟨y,r,d,q,j⟩:=keeper s v (.inr (h.first _ t))
  have z:=(yCount s r (f.bound _ q.1) q).1 d
  exact retaliate q ((f.yPair s (by omega) r j (by unfold duo;omega) (by unfold duo;omega)).loss s)

theorem Crown.atLow (s : Data a c k n) (h : Crown a c k P)
    (l : lo a k+a≤x) (r : x<hi a+a) (p : P x)
    (ih : Again a c (Crown a c k) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  by_cases b:aligned a k (cut a c P x)
  case neg =>
    intro q
    exact b fun _ e=>Classical.byContradiction fun w=>h.special s l r p e w ih q
  have f:=h.plain s
  have :=h.count;have :=(h.size s).2
  have :=(yCount s l (f.bound _ p) p).1 r
  have q:cut a c P x (hi a+a+1):=
    ⟨(h.endLine _ (by omega)).mpr (by unfold endY;omega),by unfold D;omega⟩
  have :=(yCount s (by omega) (f.bound _ q.1) q).2 (by omega)
  apply retaliate q;apply Opened.loss s
  apply f.yPair s l (by omega) _ (by unfold duo;omega) (by unfold duo;omega)
  intro _ i t
  apply b i
  refine ⟨t.low,t.high,t.on.1,?_⟩
  intro j u v p;have :=t.high
  exact t.left j u v ⟨p,by unfold D;omega⟩

theorem Crown.loss (s : Data a c k n) (h : Crown a c k P) : Loss a c off P := by
  apply Span.defend (F:=Crown a c k) (b:=endY a k) (fun _ u=>(u.plain s).bound) _ h
  intro Q f ih x p
  have g:=f.plain s
  by_cases l:x<lo a k
  · exact quiet s g.toRoom (g.quiet s) l
  by_cases v:x≤hi a
  · exact g.onV s (by omega) v p
  by_cases b:x<lo a k+a
  · exact f.onU s (by omega) b p
  by_cases r:x<hi a+a
  · exact f.atLow s (by omega) r p ih
  exact f.atHigh s (by omega) p
#print axioms Crown.loss
end Span
end
end Current.Wide.Arch

