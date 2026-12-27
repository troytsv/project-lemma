import NearLineFansBlock
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Band
theorem mate (u : cut a c P x y) (v : cut a c P y x) (d : Loss a c off (duo a c P x y)) :
    pair a c P x y := by
  have eq : duo a c P x y=duo a c P y x := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact ⟨⟨u,d⟩,v,by rw [eq] at d;exact d⟩

namespace Line

theorem highC (h : Line a c n P) (s : Size a c) (pt : ProtectedTarget a c)
    (l : c-2≤t) (u : t<a-3) :
    ¬goodAt a c off P (2*a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  intro g
  have nx : t≠2*c-3 := by have :=(h.third _ (by omega) (by omega)).mp g.1;omega
  obtain ⟨j,lo,hi,lt,stopD,par⟩ : ∃ j,2*c-3≤j ∧ j≤a-3 ∧ t<j ∧
      (t+(c-1)≤j ∨ j=a-3) ∧ (j=2*c-3 ∨ j%2=0) := by
    by_cases e:t=c-2
    · exact ⟨2*c-3,by omega,by omega,by omega,by omega,by omega⟩
    by_cases b:t<2*c-3
    · exact ⟨t+(c-1)+(t+(c-1))%2,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨a-3,by omega,by omega,by omega,by omega,by omega⟩
  have r : cut a c P (a+j) (2*a+t) := ⟨g.1,by unfold D;omega⟩
  refine stop (y:=a+j) ?_ g
  refine (mate r ⟨h.row _ (by omega) (by omega),by unfold D;omega⟩ ?_).2
  apply (h.clip s lo hi (duoFrame h.toFrame (by omega) (by omega)) (fun _ b=>b.1)
    (fun _ k v=>⟨v,by unfold D;omega⟩) pt).mpr
  constructor
  · have w:=h.thirdCount s lo hi
    have d:=dPop (a:=a) (c:=c) (l:=2*a) (r:=2*a+a) (by omega) (by omega) (by omega) r
    unfold T at w ⊢
    unfold duo
    split at w <;> omega
  · rw [pop0]
    intro z a' b p
    have :=h.above s p.1.1 (by omega)
    have d:=p.1.2;have f:=p.2;unfold D at d f;omega

theorem highD (h : Line a c n P) (s : Size a c) (pt : ProtectedTarget a c)
    (l : c-1<t) (u : t<2*c-3) :
    ¬goodAt a c off P (3*a+t) := by
  have :=s.width;have :=s.offset;have :=s.even
  let j:=2*c-1
  have j0 : j=2*c-1 := rfl
  have lo : 2*c-3≤j:=by omega
  have hi : j≤a-3:=by omega
  intro g
  have r : cut a c P (a+j) (3*a+t) := ⟨g.1,by unfold D;omega⟩
  refine stop (y:=a+j) ?_ g
  refine (mate r ⟨h.row _ (by omega) (by omega),by unfold D;omega⟩ ?_).2
  apply (h.clip s lo hi (duoFrame h.toFrame (by omega) (by omega)) (fun _ b=>b.1)
    (fun _ k v=>⟨v,by unfold D;omega⟩) pt).mpr
  constructor
  · unfold T duo
    rw [cPop (by omega) (.inr (by omega))]
    have w:=h.thirdCount s lo hi
    unfold T at w
    split at w <;> omega
  · have w:=h.fourthCount s (j:=j) (by omega) hi
    have :=dPop (a:=a) (c:=c) (l:=3*a) (r:=3*a+j) (by omega) (by omega) (by omega) r
    unfold duo;omega

end Line

end
end NearPass.Fans
