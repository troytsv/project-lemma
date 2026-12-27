import NearLineMiddlePassLiveB
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Live.remove (s : Size a c) (f : Live a c r P) (p : P (a+i)) (q : P (a+j))
    (l : 0<i) (u : i<c-2) (t : 0<j)
    (d : (i<r ∧ j+1=i ∧ j%2=1) ∨ (j=r+1 ∧ j<i ∧ P (a+r))) :
    Live a c r (duo a c P (a+i) (a+j)) := by
  have := s.width;have := s.offset;have := f.odd;have := f.lt
  let Q := duo a c P (a+i) (a+j)
  have ht : j<i := by omega
  have m : ∀ z, z<2*a → (Q z ↔ P z ∧ z≠a+j ∧ z≠a+i) := by
    intro z g
    unfold Q;rw [duoBefore (by omega) (by omega),and_comm (a:=z≠a+i)]
  have c₀ : ∀ z, 2*a≤z → z<2*a+(c-2) → (Q z ↔ P z ∧ z<2*a+j) := by
    intro z l r
    unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  have cnt : pop Q a (2*a)+2=above a P :=
    duoCount (a:=a) p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have cnt' : pop Q a (a+(c-2))+2=U a P (c-2) :=
    duoCount (a:=a) p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := f.bb;have := f.left
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.pos,f.lt,f.odd,fun _ p=>f.zone _ p.1.1,
    (m _ (by omega)).mpr ⟨f.zero,by omega,by omega⟩,(c₀ _ (by omega) (by omega)).mpr ⟨f.origin,by omega⟩,
    fun p=>f.gap p.1.1,(m _ (by omega)).mpr ⟨f.last,by omega,by omega⟩,
    (m _ (by omega)).mpr ⟨f.prev,by omega,by omega⟩,
    show pop Q a (2*a)%2=1 by omega,show pop Q a (a+(c-2))%2=0 by omega,
    ?_,?_,?_,?_,?_⟩
  · rcases d with h|h
    · obtain ⟨b,y,w,p',o,n⟩ := f.spare
      exact ⟨b,y,w,(m _ (by omega)).mpr ⟨p',by omega,by omega⟩,o,fun _ l u p=>n _ l u p.1.1⟩
    exact ⟨r,by omega,f.lt,(m _ (by omega)).mpr ⟨h.2.2,by omega,by omega⟩,f.odd,by intro z d e;omega⟩
  · rcases d with h|h
    · apply f.bstep.drop (i:=a+j) (by omega) _ (by omega)
      intro z l r;rw [show a+j+1=a+i by omega]
      exact m z (by omega)
    apply f.bstep.byEq (by omega)
    intro z l r;exact duoSame (by omega) (by omega) (by omega) (by omega)
  · intro z j₁ j₂ e
    change Q z ↔ Q (z+1)
    rw [c₀ _ (by omega) (by omega),c₀ _ (by omega) (by omega),f.cstep z j₁ j₂ e]
    exact and_congr_right (by intro _;omega)
  · intro z j₁ j₂ e
    have eq : ∀ z, 3*a<z → z<3*a+r → (Q z ↔ P z ∧ z<3*a+j) := by
      intro z l r
      unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
    change Q z ↔ Q (z+1)
    rw [eq _ (by omega) j₂,eq _ (by omega) (by omega),f.dstep z j₁ j₂ e]
    exact and_congr_right (by intro _;omega)
  rw [pop0];intro z l' q' p'
  have := (c₀ _ (by omega) q').mp p'
  have k : z≠2*a+r := fun e => f.gap (e ▸ p'.1.1)
  omega

end
end NearPass.Wing
