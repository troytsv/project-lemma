import CrestPassSingleCorner
import CrestPassDawnClear
import CrestPassDawnDown
import CoastPassBare
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast

open Screen.Coast.Narrow

theorem singleY {t : Nat} (s : Bounds a c k m) (f0 : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : ¬P (3*a+1)) (fill : ∀ j, 2≤j → j≤k+2 → P (3*a+j))
    (d : hs a P%2=1) (lo : 2≤t) (hi : t≤m)
    (_present : P (4*a+k+t)) (cap : ∀ z, P z → 4*a<z → z=4*a+k+t)
    (good : 3≤t → P (4*a) → ¬P (3*a+(k+m)) → P (3*a+(k+(m-1)))) : ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases same : P (4*a) ↔ P (3*a+(k+m))
  · intro r
    have p:=fill (m+1) (by omega) (by omega)
    let R:=cut a c P (3*a+(m+1))
    have b:Room a c (3*a) R := ⟨f0.toReady.keep s.toSize (by omega),
      fun z l u=>⟨f0.haveAt _ l u,by unfold D;omega⟩⟩
    apply (Interval.recursion.mp r).2
    refine ⟨_,p,Narrow.bare s b ⟨q0,by unfold D;omega⟩ ?_ (.inr ?_) ?_ ?_⟩
    · intro z h;apply Nat.le_of_not_gt;intro e;have :=cap z h.1 e;exact h.2 (by unfold D;omega)
    · unfold cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega),
        Nat.add_assoc (3*a) k];exact same
    · change hs a R%2=0;unfold R;rw [Dawn.dual s p (by omega) (by omega)];omega
    refine maxTwo (i:=m+1) (j:=m+1) ?_
    intro z l u h;apply Classical.byContradiction;intro e;exact h ⟨fill _ (by omega) (by omega),by unfold D;omega⟩
  by_cases b : P (4*a)
  · have h:¬P (3*a+(k+m)):=fun e=>same (iff_of_true b e)
    by_cases l : 3≤t
    · exact Single.corner (w:=false) s f0 q0 q1 fill d lo hi cap b h (.inr (good l b h)) (by simp)
    exact Single.corner (w:=true) s f0 q0 q1 fill d lo hi cap b h (.inl rfl) (by omega)
  have h:P (3*a+(k+m)):=Classical.byContradiction fun h=>same (iff_of_false b h)
  have w:=Dawn.down s f0 q0 q1 (iff_of_true (fill 2 (by omega) (by omega)) (fill 3 (by omega) (by omega)))
    (fun i l u=>fill _ (by omega) (by omega)) h (by
      intro x p l;have :=cap x p (by apply Classical.byContradiction;intro e;exact b (by rwa [show 4*a=x by omega]));omega)
  exact fun r=>(Interval.recursion.mp r).2 ⟨_,w⟩

#print axioms singleY

end
end Screen.DuoPass.FifthHigh
