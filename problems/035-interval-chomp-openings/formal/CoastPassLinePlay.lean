import CoastPassLine
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Line.play (s : Bounds a c k n) (h : Line a c n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t : pop P (4*a+2) (5*a+1) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases u : x≤4*a
    · exact h.below s x u ⟨p,g⟩
    obtain ⟨y,l,q,d,r⟩:=h.companion s p (by omega)
    have :=h.cap _ p;have :=h.cap _ q
    obtain ⟨keep,drop,e⟩:=Tandem.upperPair (a:=a) (by omega) (by omega)
      (by omega) (by omega) p q d c
    have v:=e (4*a+2) (5*a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have :=h.e
    apply (recursion.mp g).2
    refine ⟨y,⟨q,by unfold D;omega⟩,ih (pop (duo a c P x y) (4*a+2) (5*a+1)) (by omega) (P:=duo a c P x y)
      ⟨⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
        fun z l u=>(keep _ u).mpr (h.q _ l u),fun z v=>h.cap _ v.1.1⟩,?_,by omega⟩ rfl⟩
    intro j l u a
    have :=r _ l u a
    rw [drop _ (by omega),drop _ (by omega),h.pair j l u a]
    exact and_congr_right fun _=>by omega

#print axioms Line.play

end Shore
end
end Screen.Coast.Narrow
