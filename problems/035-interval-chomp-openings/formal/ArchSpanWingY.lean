import ArchSpanWing
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Wing.onY (s : Data a c k n) (h : Wing a c k n P) (l : lo a k+a≤x)
    (d : x<hi a+a) (p : P x) (ih : Again a c (Wing a c k n) P) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨t,z,v,r,g,o,f,m,e,j,b⟩:=h.band
  have a₁:=j (x-a) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at a₁
  have a₂:=a₁.mp p
  have allw:=bandCount v r g j
  have top : ¬P (hi a+a):=fun q=>by have :=h.bound s (Nat.le_refl _) q;omega
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩:=highStroke s l d p
  by_cases mt:t+a<x ∧ z<hi a
  · apply spoil s h.toRoom (by omega)
    have b₀:=m.mpr mt.2
    have bi:=h.lc;rw [left,bit1 b₀] at bi
    refine ⟨fun b=>top b.1,.inr ⟨h₀.mpr b₀,by omega,t,⟨v,by omega,
      ⟨(j _ v (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩,by omega⟩⟩
    intro i u w q;have :=(j _ u (by omega)).mp q.1;omega
  have ex : t+a=x ∨ z=hi a:=by omega
  let y:=if t+a=x then t+1+a else t+a
  have ey : (t+a=x ∧ y=t+1+a) ∨ (t+a<x ∧ y=t+a) := by unfold y;split <;> omega
  have q:cut a c P x y:=by
    have u:=j (y-a) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at u
    exact ⟨u.mpr (by omega),by unfold D;omega⟩
  apply retaliate q
  have bare:=shared2 s h.toRoom (by omega : lo a k≤x) (by omega : lo a k≤y)
  have lc:left a k (duo a c P x y)%2=0:=by
    rw [leftCount s,keep2 (by omega) (by omega),←leftCount s];exact h.lc
  have uc:mid a k (duo a c P x y)%2=0:=by
    unfold mid;rw [keep2 (by omega) (by omega)];exact h.uc
  have noRight (i) (w:lo a k+2*a≤i) (p:duo a c P x y i) : False := by
    have u:=h.bound s (by omega) p.1.1
    have z₁:=h.toReady.down s.toSize (by omega : 2*a≤lo a k+a) p.1.1 (by unfold D;omega)
    have :=(j _ (Nat.le_refl _) (by omega)).mp z₁
    have :=p.1.2;have :=p.2;unfold D at *;omega
  by_cases u:z=hi a
  · have bd:Bare a c k (duo a c P x y):=by
      refine ⟨bare,?_⟩;intro i p;apply Nat.lt_of_not_ge;intro d
      exact noRight _ ((b _ d p.1.1).2.2 u) p
    have wd:=drop2 l d (by omega) (by omega) (by omega) p q
    exact (law s bd).mpr (.inl ⟨uc,lc,by unfold w at *;omega⟩)
  apply ih _ _ p
  have ax:t+a=x:=ex.resolve_right u
  refine ⟨bare,lc,uc,?_,?_,t+2,z,by omega,by omega,g,by omega,f,?_,fun p=>False.elim (u p),?_,?_⟩
  · have leftSide:pop (duo a c P x y) (hi a+a) (lo a k+2*a)=pop P (hi a+a) (lo a k+2*a):=by
      apply popEq;intro i l g;rw [duo_eq,and_iff_left (by unfold Gone D;omega)]
    unfold narrowTop two
    rw [leftSide,pop0 (P:=duo a c P x y) (l:=lo a k+2*a) (r:=hi a+2*a)
      (fun i v _=>noRight i v)]
    exact ⟨h.pair.1,rfl⟩
  · intro i l d;exact (below2 (by omega) (by omega)).mpr (h.clear _ l d)
  · rw [below2 (by omega) (by omega)];exact m
  · intro i l w;rw [duo_eq,j i l w];unfold Gone D;omega
  exact fun _ v h=>b _ v h.1.1
#print axioms Wing.onY
end Span
end
end Current.Wide.Arch

