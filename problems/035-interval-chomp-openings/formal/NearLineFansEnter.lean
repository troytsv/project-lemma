import NearLineFansPlay
import NearLineFansSpec
import NearLineMiddlePassPairs
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Index.Early Band

theorem entry (s : Size a c) (g : Index.Early.Gate a c P) (st : Stamp a c P n)
    (f : n=16 ∨ n=19 ∨ n=22 ∨ n=28 ∨ n=31)
    (v : pop P (4*a+(c-2)) (4*a+(k a c-3))%2=0) :
    Line a c n (cut a c P (2*a+(k a c-3))) := by
  have :=s.width;have :=s.offset;have :=s.even
  have eq:k a c-3=2*c-3:=by unfold k;omega
  let Q:=cut a c P (2*a+(k a c-3))
  have e : ∀ z,3*a-3≤z → z≤3*a → (P z ↔ tag a n z) := by
    intro z l u
    have w:(z=3*a-3 ∨ z=3*a-2 ∨ z=3*a-1 ∨ z=3*a):=by omega
    rcases w with rfl|rfl|rfl|rfl
    · rw [st.1];unfold tag;omega
    · rw [st.2.1];unfold tag;omega
    · rw [st.2.2.1];unfold tag;omega
    · rw [st.2.2.2.1];unfold tag;omega
  have roof : ∀ z,Q z → z<3*a+(2*c-3) ∨ 4*a+(c-2)≤z ∧ z<4*a+(2*c-3) := by
    intro z p;have d:=p.2;unfold D at d;omega
  refine ⟨g.toFrame.keep (by omega),f,?_,?_,?_,?_,?_,roof,?_⟩
  · exact fun z l u=>⟨g.row _ l (by omega),by unfold D;omega⟩
  · intro z l u;rw [cut,and_iff_right (g.row _ (by omega) u)];unfold D;omega
  · exact fun z l u=>(and_iff_left (by unfold D;omega)).trans (e z l u)
  · exact fun z l u d _=>⟨g.next _ l (by omega) d,by unfold D;omega⟩
  · exact iff_of_true ⟨st.2.2.2.2.mpr (by omega),by unfold D;omega⟩
      ⟨g.next _ (by omega) (by omega) (by omega),by unfold D;omega⟩
  change pop Q _ _ %2=0
  rw [Gap.add _ (j:=4*a+(k a c-3)) (by omega) (by omega),Gap.add _ (l:=4*a)
    (j:=4*a+(c-2)) (by omega) (by omega),
    pop0 (l:=4*a) (by intro z l u p;have :=roof z p;omega),
    pop0 (l:=4*a+(k a c-3)) (by intro z l u p;have :=roof z p;omega),
    popEq (P:=Q) (Q:=P) (l:=4*a+(c-2)) (r:=4*a+(k a c-3))
      (fun z l u=>and_iff_left (by unfold D;omega))]
  omega

theorem completed (s : Size a c) (q : Steps a c) : CloseCut a c where
  short g st f b := by
    have :=s.width;have :=s.offset
    exact ⟨g.row _ (by omega) (by unfold k;omega),Line.play s q
      (entry s g st (by omega) (by rw [pop0 (fun z l u p=>by have :=b z p (by omega);omega)]))⟩
  full {P} g st := by
    have :=s.width;have :=s.offset
    have h : k a c-3=2*c-3:=by unfold k;omega
    constructor
    · intro w
      apply Classical.byContradiction;intro e
      obtain ⟨z,l,u,p⟩:=popPoint (show pop P (4*a+(c-2)) (4*a+(k a c-3)) ≠0 from fun v=>e (by rw [v]))
      have v:=dPop (a:=a) (c:=c) (by omega) l u p
      have b : Index.Early.Gate a c (cut a c P z) :=
        ⟨g.toFrame.keep (by omega),fun _ i j=>survives (g.row _ i j) (by omega) (by omega),
         fun _ i j k=>survives (g.next _ i j k) (by omega) (by omega)⟩
      have t : Stamp a c (cut a c P z) 31 := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · exact (and_iff_left (by unfold D;omega)).trans st.1
        · exact (and_iff_left (by unfold D;omega)).trans st.2.1
        · exact (and_iff_left (by unfold D;omega)).trans st.2.2.1
        · exact (and_iff_left (by unfold D;omega)).trans st.2.2.2.1
        · exact (and_iff_left (by unfold D;omega)).trans st.2.2.2.2
      have lost:=Line.play s q (entry s b t (by omega) (by omega))
      have swap : duo a c P z (2*a+(k a c-3))=duo a c P (2*a+(k a c-3)) z := by
        funext x;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
      exact (recursion.mp w.2).2 ⟨z,⟨p,by unfold D;omega⟩,by change Loss a c off (duo a c P _ _);rw [←swap];exact lost⟩
    exact fun v=>⟨g.row _ (by omega) (by omega),Line.play s q (entry s g st (by omega) v)⟩

end
end NearPass.Fans
