import ArchTidePair
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
def endRule (a k : Nat) (P : Pos) :=
  pop P (3*a) (4*a-1)%2=1 ∧ pop P (4*a+k) (5*a-1)%2=0

theorem last (s : Size a c k n) (o : n%2=1) (w : n+4≤k)
    (h : Room a c b P) (u : 3*a+n≤b) :
    goodAt a c off P (3*a-1) ↔ endRule a k P := by
  have :=s.sum;have :=s.offset;have :=s.big
  let Q:=cut a c P (3*a-1)
  have e:Shelf a c k n Q:=
    ⟨h.toReady.keep s (by omega),by intro y p;have :=p.2;unfold D at this;omega,
      fun y l r=>⟨h.haveAt _ l (by omega),by unfold D;omega⟩,fun p=>p.2 (.inl rfl),
      fun y l r=>⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩⟩
  have d:pop Q (3*a) (4*a)=pop P (3*a) (4*a-1):=popRestrict (by omega) (by
    intro i l r;unfold Q cut D;apply and_congr_right;intro;omega)
  have t:tips a k Q=pop P (4*a+k) (5*a-1):=popEq fun y _ _=>and_iff_left (by unfold D;omega)
  rw [goodAt,and_iff_right (h.haveAt _ (by omega) (by omega)),e.exact s o w (acceptsAll s o),
    d,t,endRule]
#print axioms last
end Tide
end
end Current.Wide.Arch

