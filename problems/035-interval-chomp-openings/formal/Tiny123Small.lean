import ReadBlind
import BothOdd
import Play
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

open JournalSix

theorem one (h : 1<a) (e : a%2=0) (x : Nat) : ¬ opening a 1 x := by
  have z : S a 1 0 := .empty
  have w : Wins a 1 .B (S a 1) := by
    apply (Physical.loses h z).mpr
    have t : Physical.positive (S a 1) = Physical.Board a 1 := by
      funext y;apply propext;exact and_congr_right (fun _=>Physical.monoid h)
    rw [t]
    obtain ⟨_,q⟩:=(CheckBlind.second (by omega) h).mpr ⟨e,rfl⟩
    exact CheckBlind.plays q
  rintro ⟨p,n,u⟩
  exact exclusive w (.choose x p n u)

theorem noTop (p : P x) (all : ∀ y,P y → D a 2 y x) : ¬Loss a 2 off P := by
  intro loss
  cases loss with
  | all _ w =>
    have v:=w x p
    cases v with
    | exit g=>exact g
    | @pick _ y q h =>
      have z : cut a 2 (cut a 2 P x) y = cut a 2 P y := by
        funext j;apply propext
        refine ⟨fun e=>⟨e.1.1,e.2⟩,fun e=>⟨⟨e.1,?_⟩,e.2⟩⟩
        exact fun d=>e.2 (D.trans (all y q.1) d)
      rw [z] at h
      exact out (w y q.1) h

theorem two (h : 2<a) (x : Nat) : ¬ opening a 2 x := by
  have r : Region a 2 := by unfold Region;omega
  rw [physicalOpen r]
  rintro ⟨p,v⟩
  have b t : Physical.Board a 2 t ↔ (a≤t ∧ t+2≤2*a) ∨ 2*a≤t := by
    unfold Physical.Board;rw [←Physical.monoid r.2.1,member r];omega
  rw [b] at p
  refine noTop (x:=x+2*a-1) ⟨(b _).mpr (by omega),by unfold D;omega⟩ ?_ v
  intro y q
  have d:=q.2;unfold D at *;omega

#print axioms one
#print axioms two
end
end Interval.Tiny

