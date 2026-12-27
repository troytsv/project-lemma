import NearLineMiddlePassTopsPair
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}

namespace Tops
open Switch


theorem strike (s : Size a c) (wl : WideLaw a c) (ox : OddExit a c) (f : IsleSix a c i P)
    (b : c-6≤w) (v : w<c-2) (e : w%2=0) (l : t<c-2) (j : r< w)
    (pos : u=w-2 ∨ 3≤w ∧ u=w-3) (tr : Trace P (3*a) (3*a+r) 2)
    (n : r≤t) (m : r≤u)
    (y : ∀ z, 3*a+r≤z → z<3*a+w → (P z ↔ z=3*a+u ∨ z=3*a+t))
    (d : t≠u) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have g (z) (i : 3*a+r≤z) (h : z<3*a+w) :
      cut a c P (3*a+t) z ↔ z=3*a+u := by rw [cut,y _ i h];unfold D;omega
  left
  apply second s wl ox (f.keep s (by omega) (by omega)) b v e pos _ ((g _ (by omega) (by omega)).mpr rfl)
    (by intro z l h;rw [g _ (by omega) h];omega)
  have prefixD : Trace (cut a c P (3*a+t)) (3*a) (3*a+r) 2 :=
    tr.byEq (fun _ _ _=>and_iff_left (by unfold D;omega))
  exact prefixD.fill (by omega) (by intro z j t;rw [g _ j (by omega)];omega)

theorem guard (s : Size a c) (four : IsleFull a c) (wl : WideLaw a c) (ox : OddExit a c)
    (f : IsleSix a c i P) (v : Top1 a c P) (l : t<c-2) (p : P (3*a+t)) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have kind : Kind a c P:=.inr (.inr v)
  obtain ⟨w,u,ww,j,h,tr,r,b,y⟩:=v
  by_cases g:t<w
  · exact below s f (by omega) (by omega) p tr (fun _ d q=>.inr (.inr
      ⟨w,u,ww,j,h,d,r,b,fun _ l t=>(q _ l t).trans (y _ l t)⟩))
  have e:=(y _ (by omega) (by omega)).mp p
  by_cases d:t<w+2
  · let m:=if t=w then w+1 else w
    have : t=w ∧ m=w+1 ∨ t=w+1 ∧ m=w := by unfold m;split <;>omega
    apply strike s wl ox f (w:=w+3) (u:=m) (by omega) (by omega) (by omega) l
      (by omega) (by omega) (tr.weaken (by omega)) (by omega) (by omega) _ (by omega)
    intro z l h;rw [y _ l (by omega)];omega
  by_cases k:t=u
  · have a1:= (kind.term s)
    obtain ⟨i,b0,h0,q,m,n⟩:=a1
    have eq : i=u := by
      have ri : w≤i := by omega
      have := (y _ (by omega) (by omega)).mp q
      by_cases low:i<u
      · exact False.elim (n (3*a+u) (by omega) (by omega) ((y _ (by omega) (by omega)).mpr (by omega)))
      omega
    apply dropY s four f kind l p
    · exact ⟨3*a+i,by omega,m.byEq (fun _ _ _=>and_iff_left (by unfold D;omega))⟩
    left;right;intro al
    have d:=al (3*a+(w+1)) (by omega) (by omega) (by omega)
    rw [cut,cut,y _ (by omega) (by omega),y _ (by omega) (by omega)] at d
    unfold D at d;omega
  have px : P (3*a+(c-6)) := (y _ (by omega) (by omega)).mpr (by omega)
  have py : P (3*a+(c-5)) := (y _ (by omega) (by omega)).mpr (by omega)
  apply pairBack s f px py (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine .inr (.inr ⟨w,u,ww,j,h,tr.byEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    w+2,.inl rfl,?_⟩)
  intro z l h;rw [duoBefore (by omega) (by omega),y _ l h];omega


end Tops

end
end NearPass.Index
