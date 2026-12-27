import ArchSpanShelf
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem Shelf.onV (s : Data a c k n) (h : Shelf a c k i P) (l : lo a k≤x)
    (d : x≤hi a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges
  obtain ⟨b,f,u,w₀,t⟩:=h.stats s
  obtain ⟨b₀,g,q,v₀⟩:=takeV s.toSize l d p
  have w₁:=bandCount (P:=cut a c P x) (Nat.le_refl _) l d
    (fun j l v=>by rw [q _ l (by omega),and_iff_right (h.fullW _ (by omega) (by omega))];omega)
  by_cases m:w a k (cut a c P x)%2=1
  · rw [ite_eq_right (by omega)] at v₀
    exact spoil s h.toRoom l ⟨g,.inr ⟨b₀.mpr ⟨t,by omega⟩,m,lo a k,
      ⟨Nat.le_refl _,by omega,(q _ (Nat.le_refl _) (by omega)).mpr
        ⟨h.fullW _ (by omega) (by omega),by omega⟩,fun _ l d=>by omega⟩,by omega⟩⟩
  obtain ⟨y,r,e,z⟩:∃ y,hi a+n≤y ∧ y≤hi a+n+1 ∧ y≠i:=by
    by_cases r:hi a+n=i
    · exact ⟨hi a+n+1,by omega,by omega,by omega⟩
    exact ⟨hi a+n,by omega,by omega,r⟩
  have j:cut a c P x y:=⟨(h.lower _ (by omega) (by omega)).mpr z,by unfold D;omega⟩
  have bd:Bare a c k (cut a c (cut a c P x) y):=by
    refine ⟨shared2 s h.toRoom l (by omega),?_⟩
    intro i p;have :=p.1.2;have :=p.2;unfold D at *;omega
  obtain ⟨e₁,e₂⟩:=lowerStroke s l d p
  obtain ⟨_,_,r₁,r₂,r₃⟩:=pass s (by omega) (by omega) j
  exact retaliate j ((law s bd).mpr (.inl ⟨by omega,by omega,by omega⟩))

theorem Shelf.onU (s : Data a c k n) (h : Shelf a c k i P)
    (l : hi a<x) (d : x<lo a k+a) (p : P x) : ¬goodAt a c off P x := by
  have :=s.ranges;have :=h.inU
  obtain ⟨b,_,u,w₀,_⟩:=h.stats s
  obtain ⟨y,r,t,q⟩:∃ y,lo a k≤y ∧ y≤hi a ∧
     ((x≤lo a k+k+1 ∧ y=lo a k) ∨ (lo a k+k+1<x ∧ y=hi a)):=by
    by_cases e:x≤lo a k+k+1
    · exact ⟨_,Nat.le_refl _,by omega,.inl ⟨e,rfl⟩⟩
    exact ⟨_,by omega,Nat.le_refl _,.inr ⟨by omega,rfl⟩⟩
  have g:cut a c P x y:=⟨(h.lower _ r (by omega)).mpr (by omega),by unfold D;omega⟩
  have bd:Bare a c k (cut a c (cut a c P x) y):=by
    refine ⟨shared2 s h.toRoom (by omega) r,?_⟩
    intro i p
    have z:i≠lo a k+2*a-1:=fun e=>h.noY (show P (lo a k+2*a-1) from e ▸ p.1.1)
    have :=p.1.2;have :=p.2;unfold D at *;omega
  obtain ⟨_,_,v₁,v₂,v₃⟩:=pass s l d p
  obtain ⟨j₁,j₂⟩:=lowerStroke s r t g
  apply retaliate g
  refine (law s bd).mpr (.inl ⟨by omega,by omega,?_⟩)
  rcases q with ⟨_,rfl⟩|⟨_,rfl⟩
  · unfold w;rw [pop0 (fun _ l d g=>g.2 (by unfold D;omega))]
  rw [topV s.toSize g];omega
#print axioms Shelf.onU
#print axioms Shelf.onV
end Span
end
end Current.Wide.Arch

