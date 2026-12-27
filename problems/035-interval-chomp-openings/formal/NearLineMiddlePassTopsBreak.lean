import NearLineMiddlePassTops
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}


theorem IsleSix.keep (s : Size a c) (f : IsleSix a c i P) (h : 3*a≤x) (v : x<3*a+(c-2)) :
    IsleSix a c i (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact ⟨f.lift s (by omega) (.inl v),f.short,fun p=>f.blank p.1,
    survives f.y (by omega) (by omega),survives f.x (by omega) (by omega)⟩

theorem IsleSix.even (s : Size a c) (f : IsleSix a c i P) (b : c-6≤t) (v : t<c-2)
    (e : t%2=0) : Burst a c t P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.short;have :=f.odd
  refine ⟨f.toFrame,.inl (fun _ _ _=>f.fullB _ (by omega) (by omega)),by omega,v,e,
    fun _ j _=>f.fullB _ j (by omega),fun _ j _=>f.before s j (by omega),?_⟩
  unfold Anchor.far
  have eq (z) (l:2*a+k a c+t≤z) (h:z<3*a) : cut a c P (a+t) z ↔ z≠3*a-3 := by
    rw [cut,and_iff_left (by unfold D;omega)]
    by_cases r:z<3*a-3
    · rw [f.fullC _ (by omega) r];omega
    refine ⟨fun p e=>f.blank (e ▸ p),fun q=>?_⟩
    rcases (show z=3*a-2 ∨ z=3*a-1 by omega) with rfl|rfl
    · exact f.y
    exact f.x
  rw [Gap.add _ (j:=2*a+k a c+t) (by omega) (by omega),
    pop0 (r:=2*a+k a c+t) (by intro z j r p;have :=p.2;unfold D at this;omega)]
  have cnt :=cutCount (x:=3*a-3) (by omega) (by omega) eq
  omega

namespace Tops
open Switch

theorem second (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) (f : IsleSix a c i P)
    (b : c-6≤t) (v : t<c-2) (e : t%2=0)
    (pos : u=t-2 ∨ 3≤t ∧ u=t-3) (tr : Trace P (3*a) (3*a+u) 2)
    (p : P (3*a+u)) (blank : ∀ z,3*a+u<z → z<3*a+t → ¬P z) :
    ¬Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have m := Switch.solved s wl ox (rightReply s (f.even s b v e)
    (fun _ _ _ _ _ _ _=>f.fullB _ (by omega) (by omega)) pos tr p
    (fun _ j _=>blank _ j (by omega)))
  have eq : duo a c P (a+t) (3*a+(t-1))=cut a c P (a+t) := by
    funext z;apply propext
    refine ⟨And.left,fun h=>⟨h,?_⟩⟩
    have := f.roof _ h.1
    have : z≠3*a+(t-1) := fun y=>blank _ (by omega) (by omega) (y ▸ h.1)
    unfold D;omega
  rw [eq] at m;exact Hall.done (f.fullB _ (by omega) (by omega)) m


theorem yPair (s : Size a c) (four : IsleFull a c) (f : IsleSix a c i P)
    (dawn : Dawn a c P) (even : weight a c P%2=0) (ready : Ready a c P ∨ BriefPoint a c P) :
    ¬Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.short
  by_cases d:Bad a c P
  · exact badWin s f.toFlex d
  let Q := cut a c P (3*a-2)
  have v : Four a c i Q := ⟨f.lift s (by omega) (.inl (by omega)),fun p=>f.blank p.1,
    fun p=>p.2 (.inl rfl),survives f.x (by omega) (by omega),by omega⟩
  have eq (z) (j:3*a≤z) (h:z<3*a+(c-2)) : Q z ↔ P z :=
    and_iff_left (by unfold D;omega)
  apply Hall.done f.y
  apply four v f.short _ _ _ (badTransfer d (fun _ _ _=>eq _ (by omega) (by omega)))
  · obtain ⟨h,l,tr⟩:=dawn
    by_cases high : h<3*a+(c-2)
    · exact ⟨h,l,tr.byEq (fun _ j _=>eq _ j (by omega))⟩
    rcases tr.trim (i:=3*a+(c-6)) (by omega) (by omega) with g|⟨k,_,_,v,_,g,_,_⟩
    · exact ⟨_,by omega,g.byEq (fun _ j _=>eq _ j (by omega))⟩
    exact ⟨_,by omega,(g.weaken v).byEq (fun _ j _=>eq _ j (by omega))⟩
  · unfold weight;rw [popEq eq];exact even
  rcases ready with (g|g)|⟨u,b,p,⟨m,r⟩,n⟩
  · exact .inl (.inl ((eq _ (by omega) (by omega)).mpr g))
  · exact .inl (.inr (fun h=>g (h.byEq (by omega)
      (fun _ _ _=>(eq _ (by omega) (by omega)).symm))))
  exact .inr ⟨u,b,(eq _ (by omega) (by omega)).mpr p,⟨m,r.byEq (fun _ j _=>eq _ j (by omega))⟩,
    fun _ l h p=>n _ l h p.1⟩


end Tops

end
end NearPass.Index
