import GXList
import EvenGuard
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

open EvenCut (Size cutN island window)
theorem windows (g : F a c r d m s) (e : d≠2*m) :
    Windows a c (Physical.Board a c) (cutN a c) (window a c) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have eq : cutN a c=origin a c d+(a+(m-2)) := by unfold cutN origin; omega
  intro Q f; rw [eq] at f
  constructor
  · rintro ⟨x,h,v⟩
    obtain ⟨i,_,l,u,z,p⟩ := (listX g e f (x:=x) (by omega)).mp v
    refine ⟨a-2*m+2+i,a-m+2+i,⟨m-2-i,by omega,by omega,by omega,by omega⟩,?_⟩
    rw [show cutN a c+(a-2*m+2+i)=origin a c d+(2*a-m+i) by omega,
      show cutN a c+(a-m+2+i)=origin a c d+(2*a+i) by omega]
    exact p
  rintro ⟨l,u,⟨j,q,z,y,w⟩,p⟩
  let i := m-2-j
  have b : 2≤i ∧ i<m-2 ∧ i%2=0 := by unfold i; omega
  refine ⟨origin a c d+i,by omega,(listX g e f (by omega)).mpr
    ⟨i,rfl,b.1,b.2.1,b.2.2,?_⟩⟩
  rw [show origin a c d+(2*a-m+i)=cutN a c+l by unfold i; omega,
      show origin a c d+(2*a+i)=cutN a c+u by unfold i; omega]; exact p

theorem noEarly (p : Size a c) :
    Windows a c (Physical.Board a c) (cutN a c) (window a c) := by
  have := p.wide; have := p.offset
  exact windows (field p.offset (by omega) p.aEven p.cEven) (by omega)

theorem fromIsland (p : Size a c) :
    Local a c off (Physical.Board a c) (cutN a c) (island a c) off :=
  EvenCut.first p (noEarly p)

#print axioms listX
#print axioms noEarly
#print axioms fromIsland
end
end EvenG
