import CrestPassMidFront
import EdgeFifthSync
import CoastPassUniversal
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def little (a m : Nat) (P : Board) := pop P (4*a+3) (4*a+m+1)
def spare (a k m : Nat) (P : Board) := pop P (4*a+m+1) (4*a+k-2)

structure Deck (a c k m : Nat) (P : Board) : Prop extends Skin a c k m P where
  no : ¬P (5*a)
  cap : ∀ z, P z → z≤5*a+1
  odd : pop P (4*a+3) (5*a)%2=1
  free : little a m P + 1 ≤ spare a k m P

variable (s : Bounds a c k m) (h : Deck a c k m P)
include s h

theorem Deck.highAll (l:4*a-m≤x) (u:x<4*a-1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases g : left a (m+1) P%2=0
  · exact h.high s l u (.inr g)
  have t:=h.free;unfold spare at t
  obtain ⟨z,mz,uz,p,first⟩:=popMin (P:=P) (l:=4*a+m+1) (r:=4*a+k-2) (by omega)
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
  let y:=3*a+(r+1)
  let R:=duo a c P x y
  have yy:y=3*a+(r+1):=rfl
  have f : Room a c (3*a) R:=CrestPass.kept s.toSize h.room (by omega) (by omega)
  have keep(z) (v:3*a≤z) (b:z≤4*a) : R z ↔ z≠x ∧ z≠y:=by
    unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
  have high(z) (v:4*a<z) : R z ↔ P z ∧ z≤4*a+r:=by
    unfold R duo cut;rw [and_assoc];apply and_congr_right;intro q;have :=h.cap _ q;unfold D;omega
  have e : pop R (4*a+1) (4*a+k+2)%2=0 := by
    rw [popRestrict (P:=P) (t:=4*a+r+1) (by omega) (by
      intro z b v;rw [high z b];exact and_congr_right (fun _=>by omega)),grow _ (by omega),bit1 p,
      Rim.popAdd _ (j:=4*a+m+1) (by omega) (by omega),pop0 (l:=4*a+m+1) first]
    unfold left at g;rw [←Nat.add_assoc] at g;omega
  have q := Current.Wide.Arch.EdgeFifth.synced (i:=x-3*a) (j:=r+1) (P:=R) s.toSize s.e (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro Q f κ z l
      apply Narrow.allLow s f ((κ 0 (by omega)).mpr (by omega)) ((κ _ (by omega)).mpr (by omega))
        ((κ _ (by omega)).mpr (by omega)) z l)
    f (by intro z v;rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)];omega)
    (by intro z p;by_cases b:4*a<z;have :=(high _ b).mp p;omega;omega)
    (by rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)];omega) e
  exact (h.f.pairOn (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) q).reject

#print axioms Deck.highAll

end
end Screen.DuoPass.Middle
