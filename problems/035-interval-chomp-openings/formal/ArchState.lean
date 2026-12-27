import ArchFlags
import ArchEnds
import ArchEarly
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
structure Exact (a k n b : Nat) (P : Pos) (s : State) : Prop where
  cuts : Flags a k n b P s
  lo : Low P (2*a+b) (2*a+(n+1)) s.low
  hi : High P (2*a+k+b) (3*a) s.high
  seen : Any P (2*a+k+b) (3*a) s.any
  num : s.odd.toNat=pop P (2*a+k+b) (3*a)%2

theorem start (g : Size a c k n) : Exact a k n (n+1) P blank := by
  have :=g.sum;have :=g.offset
  constructor
  · intro d q
    have r : flag blank d q=false := by cases d <;>cases q <;>rfl
    rw [r];constructor
    · intro h;contradiction
    rintro ⟨i,p⟩
    have :=p.1;have :=p.2.1;omega
  · intro y w z;omega
  · intro y w z;omega
  · constructor
    · intro h;cases h
    rintro ⟨x,u,v,_⟩;omega
  rw [pop0 (by intro z h j;omega)];rfl

theorem project (s : State) (p q j : Bool) :
    let t:=move s p q j
    t.odd=s.odd ∧ t.any=s.any ∧ t.high=s.high ∧ t.low=(if p then j else s.low) := by
  cases p <;>cases q <;>exact ⟨rfl,rfl,rfl,rfl⟩

theorem lower (g : Size a c k n) {s : State} (h : Exact a k n (b+1) P s)
    (v : 0<b) (u : b≤n) : Exact a k n b P (join a k b P s) := by
  have :=g.sum;have :=g.offset
  refine ⟨h.cuts.lower v u h.num (by omega),?_,?_,?_,?_⟩
  · unfold join State.readN;rw [ (project _ _ _ _).2.2.2 ];exact stepLow h.lo
  · unfold join State.readN;rw [ (project _ _ _ _).2.1, (project _ _ _ _).2.2.1 ]
    exact stepHigh h.seen h.hi g.odd
  · unfold join State.readN;rw [ (project _ _ _ _).2.1 ]
    exact stepAny (by rw [Nat.add_assoc];exact h.seen) (by omega)
  unfold join State.readN;rw [ (project _ _ _ _).1 ]
  exact stepOdd (by rw [Nat.add_assoc];exact h.num) (by omega)

def final (s : State) (a : Nat) (P : Pos) : State :=
  (s.readD (ink P (2*a)) false).act 6 (ink P (3*a))

theorem lastBit (d e b : Bool) :
    ((d != b)==e)=true ↔ (d.toNat+e.toNat+b.toNat)%2=0 := by
  cases d <;> cases e <;> cases b <;> decide

theorem finish (g : Size a c k n) (r : Ready a c P) {s : State} (h : Exact a k n 1 P s) :
    (final s a P).alarm=true ↔ Early a c P := by
  have lo:=stepLow (b:=0) h.lo
  let t:=s.readD (ink P (2*a)) false
  have hl : Low P (2*a) (2*a+(n+1)) t.low := by
    change Low P (2*a) (2*a+(n+1)) (if ink P (2*a) then false else s.low) at lo
    unfold t State.readD;split <;>rename_i q <;>simp [q] at lo <;>exact lo
  have hi : High P (2*a+k+1) (3*a) t.high := by
    unfold t State.readD;split <;>exact h.hi
  change (t.d && ((t.low != ink P (3*a)) == t.high))=true ↔ _
  have f : t.d=true ↔ ∃ i, Possible a k n P 0 i true false := h.cuts.zero true false
  rw [Bool.and_eq_true,lastBit,f,inkNat,early g r hl hi]
#print axioms finish
end
end Current.Wide.Arch

