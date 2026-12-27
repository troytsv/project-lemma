import ArchSpanSkew
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Opened.upperY (s : Data a c k n) (h : Opened a c k P)
    (l : lo a k+a≤x) (p : P x) (w₁ : w a k (cut a c P x)%2=0)
    (ih : Again a c (Opened a c k) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  have z:=yCount s l (h.bound _ p) p
  have :=h.matchY
  have f₀:high a k (cut a c P x)%2=1:=by
    by_cases d:x<hi a+a
    · have :=z.1 d;omega
    have :=z.2 (by omega);omega
  unfold high at f₀
  obtain ⟨y,r,t,q⟩:=popPoint (P:=cut a c P x) (l:=hi a+a) (r:=endY a k) (by omega)
  have e:=(yCount s (by omega) t q).2 r
  apply retaliate q;apply ih _ _ p
  unfold high at e
  apply h.toPlain.yPair s l (by omega) _ (by unfold duo;omega) (by unfold high duo;omega)
  intro d i g
  have v:¬short a k P:=fun b=>d fun i t=>b _ t.1.1
  have f:hi a+a≤x:=by
    apply Nat.le_of_not_gt;intro u
    have :=z.1 u
    exact v (h.boundY (by omega))
  have b:= (h.exit.resolve_left v).2
  apply b i
  refine ⟨g.low,g.high,g.on.1.1,?_⟩
  intro j l r p;have :=g.high
  exact g.left j l r ((below2 (by omega) (by omega)).mpr p)

theorem Opened.loss (s : Data a c k n) (h : Opened a c k P) : Loss a c off P := by
  refine Span.defend (F:=Opened a c k) (b:=endY a k) (fun _ t=>t.bound) ?_ h
  intro Q f ih x p
  by_cases l:x<lo a k
  · exact quiet s f.toRoom (f.toPlain.quiet s) l
  by_cases g:x≤hi a
  · exact f.toPlain.onV s (by omega) g p
  by_cases d:x<lo a k+a
  · apply f.toPlain.onU s _ (by omega) d p
    by_cases t:w a k Q%2=0
    · exact .inl t
    exact .inr fun _ v=>f.boundY (by omega) _ v.1
  by_cases b:w a k (cut a c Q x)%2=0
  · exact f.upperY s (by omega) p b ih
  exact f.lowerY s (by omega) p (by omega) ih
#print axioms Opened.loss
end Span
end
end Current.Wide.Arch

