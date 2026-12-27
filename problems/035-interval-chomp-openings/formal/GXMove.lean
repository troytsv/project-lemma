import GXClear
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Crest.move (g : F a c r d m s) (b : Crest a c r d m P) (h : i<m-2) :
    goodAt a c (wake a d m) P i ↔ i%2=0 ∧
      (pop P (2*m-2) (r+1)+(if i=0 then 1 else 0))%2=0 ∧
      pop P (2*a-m+i) (2*a+i)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have w : shelf r i≤r+2 := by unfold shelf; split <;> omega
  rw [goodAt,and_iff_right (b.head _ h),(b.hit g h).value g]
  rw [popEq (P:=cut a c P i) (Q:=P) (l:=2*m-2) (r:=shelf r i)
    (by intro z l u; exact and_iff_left (show ¬D a c i z by unfold D; omega)),
    popEq (P:=cut a c P i) (Q:=P) (l:=2*a-m+i) (r:=2*a+i)
    (by intro z l u; exact and_iff_left (show ¬D a c i z by unfold D; omega))]
  unfold shelf
  split
  · rw [show r+2=r+1+1 by omega,pop,ite_eq_left (by omega),bit1 (b.full _ (by omega) (by omega))]
  omega

theorem Crest.mid (g : F a c r d m s) (b : Crest a c r d m P)
    (l : 2*m-2≤x) (h : x<r+1) :
    Crest a c r d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨b.free,b.front.cutAt (by omega),fun z k=>(before (by omega)).mpr (b.head z k),
    fun z p q=>⟨b.full _ p q,by unfold D; omega⟩⟩

theorem Crest.midHit (g : F a c r d m s) (b : Crest a c r d m P)
    (full : ∀ x, 2*m-2≤x → x<r+1 → P x)
    (l : 2*m-2≤x) (h : x<r+1) :
    goodAt a c (wake a d m) (cut a c P x) 0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  rw [(b.mid g l h).move g (by omega),ite_eq_left rfl,
    pop0 (l:=2*a-m+0) (by intro z u v p; exact p.2 (by unfold D; omega))]
  have y := popDrop (Q:=cut a c P x) l h (full _ l h)
    (by intro z u v; exact and_congr_right fun _=>by unfold D; omega)
  rw [popfull full] at y; omega
end
end EvenG
