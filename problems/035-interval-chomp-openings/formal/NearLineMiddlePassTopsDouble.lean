import NearLineMiddlePassTopsSecond
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}

namespace Tops
open Switch


theorem twin (s : Size a c) (four : IsleFull a c) (wl : WideLaw a c) (ox : OddExit a c)
    (f : IsleSix a c i P) (v : Top2 a c P) (l : t<c-2) (p : P (3*a+t)) : Reply a c i P t := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have kind : Kind a c P:=.inr (.inl v)
  obtain ⟨tr,u,j,h,r,b,y⟩:=v
  by_cases g:t<c-8
  · exact below s f (by omega) (by omega) p tr (fun _ d q=>.inr (.inl
      ⟨d,u,j,h,r,b,fun _ l t=>(q _ l t).trans (y _ l t)⟩))
  have e:=(y _ (by omega) (by omega)).mp p
  by_cases d:t=c-7
  · apply strike s wl ox f (w:=c-6) (u:=c-8) (by omega) (by omega) (by omega) l
      (by omega) (by omega) tr (by omega) (by omega) _ (by omega)
    intro z l h;rw [y _ l (by omega)];omega
  by_cases d:t=c-8
  · by_cases g:r=c-6 ∧ c-4≤u
    · apply strike s wl ox f (w:=c-4) (u:=c-7) (by omega) (by omega) (by omega) l
        (by omega) (by omega) tr (by omega) (by omega) _ (by omega)
      intro z l h;rw [y _ l (by omega)];omega
    apply dropY s four f kind l p
    · exact ⟨3*a+(c-8),by omega,(tr.weaken (by omega)).byEq
        (fun _ _ _=>and_iff_left (by unfold D;omega))⟩
    left;right;intro al
    have v:=al (3*a+(c-8)) (by omega) (by omega) (by omega)
    rw [cut,cut,y _ (by omega) (by omega),y _ (by omega) (by omega)] at v
    unfold D at v;omega
  by_cases g:r=c-6
  · left
    apply badWin s (f.keep s (x:=3*a+t) (by omega) (by omega)).toFlex
    refine ⟨c-7,c-4,by omega,by omega,by omega,by omega,by omega,?_,.inr ⟨by omega,?_⟩⟩
    · rw [popSingle (x:=3*a+(c-7)) (by omega) (by omega)
        (by rw [cut,y _ (by omega) (by omega)];unfold D;omega) (by
          intro z j k p;rw [cut,y _ (by omega) (by omega)] at p;unfold D at p;omega)]
    intro z j k;rw [cut,y _ (by omega) (by omega)];unfold D;omega
  have px : P (3*a+(c-6)) := (y _ (by omega) (by omega)).mpr (by omega)
  by_cases k:t=u
  · apply pairBack s f px p (by omega) (by omega) (by omega) (by omega) (by omega) (.inr rfl)
    refine .inr (.inl ⟨tr.byEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
      c-5,by omega,by omega,c-6,.inl rfl,?_⟩)
    intro z l h;rw [duoBefore (by omega) (by omega),y _ l h];omega
  have py : P (3*a+(c-5)) := (y _ (by omega) (by omega)).mpr (by omega)
  apply pairBack s f px py (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine .inr (.inl ⟨tr.byEq (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    u,j,h,c-6,.inl rfl,?_⟩)
  intro z l h;rw [duoBefore (by omega) (by omega),y _ l h];omega


end Tops

end
end NearPass.Index
