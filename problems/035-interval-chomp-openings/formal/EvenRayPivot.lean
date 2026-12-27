import EvenRaySteps
import EvenRayIslandEnd
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

/-- The board after B_{r-1}, C_0. -/
def E (a r : Nat) : Board := fun z => z+1<2*a+r ∧ z+1≠a+r ∧ z≠2*a

theorem seedE : Seed a r (E a r) :=
  fun _ _ h k _ => ⟨by omega,h,k⟩

theorem longE (s : Size a c r m) (u : r<i) (v : i<a) (par : i%2=1) :
    Twin a c (E a r) i (2*a+r-2) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc; have := s.rm
  refine ⟨seedE.rowA s v,by unfold E; omega,by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c (E a r) i (2*a+r-2)
  refine Island.loss (i:=i) ?_ s
  refine ⟨u,v,par,(fun _ t => seedE.base s v (by omega) t),?_,?_,?_⟩
  · intro z t; unfold T duo cut E D; omega
  · intro z h b; unfold duo cut E D at h; omega
  have cs : pop W (2*a) (2*a+a)=2*a+r-2-(2*a+i-m) := by
    apply band (by omega) (by omega)
    intro z h b; unfold W duo cut E D; omega
  change pop W (2*a) (2*a+a)%2=0
  omega

theorem shortE (s : Size a c r m) (b : j+2≤r)
    (d : (i=r ∧ (j=0 ∨ j%2=1)) ∨ (i=r-1 ∧ j%2=0)) :
    Twin a c (E a r) i (a+j) := by
  have := s.am; have := s.m3; have := s.ev; have := s.od; have := s.mc; have := s.rm
  refine ⟨seedE.rowA s (by omega),seedE.rowB s (by omega) (by omega),
    by unfold D; omega,by unfold D; omega,?_⟩
  let W := duo a c (E a r) i (a+j)
  have bot' (z) (t : z<a) : W z ↔ z≠i := seedE.base s (by omega) (by omega) t
  have bots := botOne (by omega) bot'
  have bs : pop W a (a+a)+1=a+r-1-a := by
    apply notch (x:=a+j) (by omega) (by omega) (by omega) (by omega)
    intro z h t; unfold W duo cut E D; omega
  have cs : pop W (2*a) (2*a+a)=2*a+j-(2*a+i-m) := by
    apply band (by omega) (by omega)
    intro z h t; unfold W duo cut E D; omega
  unfold bot at bots
  apply stack (P:=W) s (by rw [Nat.zero_add]; omega) (by omega) (by omega)
  · intro z h; unfold W duo cut E D at h; omega
  · exact (bot' 0 (by omega)).mpr (by omega)
  intro z h k; unfold W duo cut E D at k ⊢; omega

theorem reduceE (g : Block a r P) (s : Size a c r m) (v : Loss a c off (E a r)) :
    Twin a c P (a+r-1) (2*a) := by
  have := s.am; have := s.m3; have := s.mc; have := s.rm
  refine ⟨g _ (by omega),g _ (by omega),by unfold D; omega,by unfold D; omega,?_⟩
  have e : duo a c P (a+r-1) (2*a)=E a r := by
    funext z; apply propext; unfold duo cut E D
    constructor
    · rintro ⟨⟨_,_⟩,_⟩; omega
    intro w; exact ⟨⟨g _ (by omega),by omega⟩,by omega⟩
  rw [e]; exact v

end
end Layers.Ray
