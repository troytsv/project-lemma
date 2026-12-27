import NearLineMiddleSwitchMask
import NearLineMiddlePassDoubleSpec
import NearLineMiddlePassChipRow
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch

theorem guardCut (s : Size a c) (d : l<r) (u : t<c-2)
    (w : ¬Special c l r) : r<t → r%2=1 → l%2=0 ∧ l+1<r := by
  have :=s.offset;have :=s.even;unfold Special Inner at w;omega

theorem Strip.lowB (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) : StripEarly a c := by
  intro q l r P t f n v e
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.start;have :=f.left;have :=f.mid;have :=f.right
  have none : ∀ z, 2*a+k a c≤z → z<3*a → ¬P z := by
    intro z b w;rw [f.cols _ (by omega) w];omega
  have d : Burst a c t P := by
    refine ⟨f.toFrame,.inr ⟨c-1,c-1+q,by omega,by omega,by omega,fun i _ b=>f.row i b⟩,n,v,e,?_,?_,?_⟩
    · intro z l w
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
      exact (f.row _ (by omega)).mpr (by omega)
    · intro z l w;rw [f.cols _ l (by omega)];omega
    unfold Anchor.far;rw [pop0 (fun z l w p=>none z l w p.1)]
  apply Returns.act s wl ox d (fun z l w p=>False.elim (none z l w p))
  apply Switch.mask n e f.start f.odd f.left f.mid (guardCut s f.mid v f.guard)
  intro z l w;rw [f.strip _ l];omega

theorem actRow (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c)
    (f : Fold.Core a c i P) (l : 2≤t) (v : t<c-2) (e : t%2=0) (u : Returns a t P) :
    Quiet a c P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have m : ∀ z, 2*a≤z → z<2*a+t → P z := fun _ j r=>f.before s j (by omega)
  by_cases o : Anchor.far a c (cut a c P (a+t))%2=0
  · exact Returns.act s wl ox ⟨f.toFrame,.inl (fun _ _ _=>f.fullB _ (by omega) (by omega)),
        l,v,e,fun _ j r=>f.fullB _ j (by omega),m,o⟩
        (fun _ _ _ _ _ _ _=>f.fullB _ (by omega) (by omega)) u
  exact Fold.oddTail s f.toFrame f.fullB (m _ (by omega) (by omega)) (m _ (by omega) (by omega)) l
    (by omega) (by rw [Fold.tally s (by omega) m];omega)

theorem Double.lowB (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) : DoubleEarly a c := by
  intro i l r P t f w n v e
  apply actRow s wl ox f.toCore n v e
  apply Switch.mask n e (q:=1) (by omega) rfl f.low f.sep (guardCut s f.sep v w)
  intro z j u;rw [f.mask z j (by omega)];omega

#print axioms Double.lowB
#print axioms Strip.lowB
end
end NearPass.Index
