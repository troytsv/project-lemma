import LastCutLocal
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000


theorem silent (e : Edge a c m) (pt : LastCut.PTest a c m) (rt : RLaw a c m) :
    Silent a c (Physical.Board a c) (13*a-2*c+1) := by
  have :=e.eq;have :=e.small;have :=e.cm
  have g : Region a c := by unfold Region;omega
  let b:=8*a-2*c+(2*a+2*m)
  have hb : 2*a≤b := by unfold b; omega
  have mbase : b+(10*m+1)=13*a-2*c+1 := by unfold b; omega
  have any : ∀ i,a≤i → coast a (2*m) m i := by intros; unfold coast;omega
  intro Q h x u w
  have frozen : Frozen a c (Physical.Board a c) b (coast a (2*m) m) Q := by
    refine ⟨⟨h.1,fun _ v=>h.2.1 _ (by omega),h.2.2⟩,?_⟩
    intro z p k
    by_cases v : z<b+a
    · exact h.2.1 z (by omega) p
    exact False.elim (k ⟨z-b,any _ (by omega),by omega⟩)
  have view : LastCut.Initial a c m (slide b (coast a (2*m) m) Q) := by
    refine ⟨fun _ p=>p.1,fun i v p => ⟨p,h.2.1 _ (by omega) (fullAfter g hb i)⟩,?_⟩
    intro y py z pz d
    exact ⟨pz,h.2.2 (b+y) py.2 (b+z) (fullAfter g hb z) (by unfold D at d ⊢;omega)⟩
  obtain ⟨quiet,stop⟩:=LastCut.localCut e pt rt view
  obtain ⟨i,t,k⟩:=(((physical e).gate any).moves frozen quiet).mp w
  exact stop i (by unfold b at *;omega) k

#print axioms silent

end
end EvenG.LastFront
