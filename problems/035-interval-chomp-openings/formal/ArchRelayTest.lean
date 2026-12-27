import ArchRelayGrow
import ArchRelayEdgeLoss
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
def Eligible (k n j : Nat) := n<j ∧ j≤k+1 ∧ j%2=0
theorem startLong (s : Size a c k n) (o : n%2=1) (e : n<k)
    (h : Room a c b P) (u : 4*a≤b)
    (p : pop P (4*a+1) (4*a+(n+1))%2=0) :
    Long a c k n (n+1) (cut a c P (2*a+(n+1))) := by
  have :=s.offset;have :=s.sum;have :=s.wide;have :=s.big
  refine ⟨window s o h u (by omega) (by omega) (by omega),by omega,by omega,
    fun y l r=>⟨h.haveAt y (by omega) (by omega),by unfold D;omega⟩,?_,?_⟩
  · intro y l r;unfold cut D
    rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega
  rw [span_eq s (by omega) (by omega),show n+1-n=1 by omega,p]

theorem longCase (s : Size a c k n) (o : n%2=1) (e : n<k)
    (f : Foundation a c k n) (v : Support a c k n)
    (h : Room a c b P) (u : 4*a≤b) (l : n<j) (r : j≤k+1) (w : j%2=0) :
    goodAt a c off P (2*a+j) ↔ pop P (4*a+(j-n)) (4*a+j)%2=0 := by
  by_cases z : j=n+1
  case neg => exact localTest s o f h u l r w (.inl z)
  subst j
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  constructor
  · intro p
    apply Classical.byContradiction;intro e₀
    obtain ⟨_,_,_,g⟩:=removeHigh s o f h u l r w (by omega)
    exact g.reject p
  rw [show n+1-n=1 by omega]
  intro p
  exact ⟨h.haveAt _ (by omega) (by omega), joinLong s o e f v (startLong s o e h u p)⟩

theorem allCandidates (s : Size a c k n) (o : n%2=1)
    (f : Foundation a c k n) (v : Support a c k n) (g : Portable a c k n)
    (h : Room a c b P) (u : 4*a≤b) (d : Eligible k n j) :
    goodAt a c off P (2*a+j) ↔ pop P (4*a+(j-n)) (4*a+j)%2=0 ∧
       (k=n → ¬P (4*a+1)) := by
  obtain ⟨l,r,w⟩:=d
  have :=s.wide
  by_cases e : k=n
  · subst k
    rw [show j=n+1 by omega,show n+1-n=1 by omega,shortCase s g f h u]
    simp
  rw [longCase s o (by omega) f v h u l r w,and_iff_left (fun i=>False.elim (e i))]
#print axioms allCandidates
end Relay
end
end Current.Wide.Arch

