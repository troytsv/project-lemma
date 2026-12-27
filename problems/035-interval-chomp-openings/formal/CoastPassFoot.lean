import CoastPassLedge
import CoastPassBeachLoss
import CrossShore
import CrossRimDone
import CrossWide
import DuoPassFinalPairs
import DuoPassShore
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass

structure Foot (a c k n:Nat) (P:Board) : Prop where
  f:Room a c (4*a+1) P
  cap:∀ z,P z→z≤5*a+k+1
  one:P (4*a+1)
  near:P (4*a+2) ∨ (P (4*a+3) ∧ P (4*a+4))
  extra:P (4*a+3) ∨ P (4*a+4)
  parity:pop P (4*a+1) (5*a+1)%2=0
variable (s : Bounds a c k n) (h : Foot a c k n P)
include s h

omit s in
theorem Foot.room : Room a c (3*a) P := ⟨h.f.toReady,fun z l u=>h.f.haveAt _ l (by omega)⟩

theorem Foot.mirror (l:4*a+3≤x) (u:x≤5*a) (q:P x)
    (v:P (4*a+2) ∨ x=4*a+3) : Answer a c P (4*a+1) x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  let T:=duo a c P (4*a+1) x
  have eq(z)(l:z≤5*a):T z ↔ P z ∧ z≠4*a+1 ∧ z≠x:=by
    simp only [T,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  have m : Lower a c T := by
    refine ⟨CrestPass.kept s.toSize h.room (by omega) (by omega),fun z l u=>
      (eq _ (by omega)).mpr ⟨h.f.haveAt _ (by omega) (by omega),by omega,by omega⟩,?_⟩
    intro z p;have :=h.cap z p.1.1;have :=p.1.2;unfold D at this;omega
  refine ⟨h.one,⟨q,by unfold D;omega⟩,m.mirror s (shells s) ?_ ?_⟩
  · intro j lj uj p min
    by_cases w:P (4*a+2)
    · have j2:j≤2:= by
        apply Nat.le_of_not_gt;intro b
        exact min 2 (by omega) b ((eq _ (by omega)).mpr ⟨w,by omega,by omega⟩)
      omega
    have v':=v.resolve_left w
    have g:=h.near.resolve_left w
    have j4:j≤4:= by
      apply Nat.le_of_not_gt;intro b
      exact min 4 (by omega) b ((eq _ (by omega)).mpr ⟨g.2,by omega,by omega⟩)
    have :=p.2;unfold D at this;omega
  have p:=h.parity
  rw [Gap.add P (by omega:4*a+1≤4*a+2) (by omega),popSingle (by omega) (by omega) h.one
     (by intro z l u _;omega)] at p
  have e:=popDrop (Q:=T) (by omega:4*a+2≤x) (by omega:x<5*a+1) q (by intro z l u;rw [eq _ (by omega),and_iff_right (by omega:z≠4*a+1)])
  change pop T (4*a+2) (5*a+1)%2=0
  omega

theorem Foot.head : ¬goodAt a c off P (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  by_cases v:P (4*a+3)
  · exact (h.mirror s (by omega) (by omega) v (.inr rfl)).reject
  exact (h.mirror s (by omega) (by omega) (h.extra.resolve_left v)
    (.inl (h.near.resolve_right (fun g=>v g.1)))).reject

theorem Foot.duck (l:4*a+3≤x) (u:x≤5*a) (q:P x)
    (v:P (4*a+2) ∨ x=4*a+3) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  exact ((h.mirror s l u q v).flip (by unfold D;omega)).reject
#print axioms Foot.mirror
#print axioms Foot.head
end Bay
end
end Screen.Coast
