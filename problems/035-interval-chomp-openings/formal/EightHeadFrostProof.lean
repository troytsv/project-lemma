import EightHeadFrostBand
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

variable {A:Nat→Nat}
theorem descent (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (hy:y=2∨y=4)
    (fixed:∀ w:Fin 128, accepted g y A w.val=true)
    (f:Fibre a y P m w) :
    Loss a 8 (Regular.mark a g) P ↔ (A w).testBit m := by
  induction e:count P (3*a) using Nat.strongRecOn generalizing P m w with
  | ind n ih =>
    have next {x t q:Nat} (p:P x) (b:Fibre a y (cut a 8 P x) t q) :=
      ih _ (e ▸ dropSize a 8 p _ (by have:=f.cap _ p;omega)) b rfl
    have code:A w=rule g y w A:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp (fixed ⟨w,f.ws⟩)).1
    rw [code,rule]
    by_cases no:w=0
    · rw [ite_eq_left no];exact finish_ok lo hg hy f o no
    rw [ite_eq_right no,Nat.testBit_xor,sky_ok f.ms,Bool.true_xor,Bool.not_eq_true',←Bool.not_eq_true,
      Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,clash_ok lo hy f o hg,
      some_eq,some_eq,recursion]
    constructor
    · rintro ⟨dark,none⟩ ((p|p)|p)
      · rcases p with bad|⟨x,_,_,q⟩
        · exact dark bad
        exact none ⟨x,q⟩
      · obtain ⟨j,t,p⟩:=p
        split at p
        · rename_i c
          have q:=(f.high _ t).mp c
          exact none ⟨_,q,(next q (toUpper lo f t c)).mpr p⟩
        simp at p
      obtain ⟨i,t,p⟩:=p
      obtain ⟨c,h⟩:=(trial_ok f.ms (by omega) t w A).mp p
      have q:=(f.read _ t).mp c
      exact none ⟨_,q,(next q (toSlot lo hy f t c)).mpr h⟩
    intro no
    refine ⟨fun p=>no (.inl (.inl (.inl p))),?_⟩
    rintro ⟨x,p,h⟩
    rcases locate lo hy f p with ⟨l,u⟩|⟨i,t,rfl⟩|⟨j,t,rfl⟩
    · exact no (.inl (.inl (.inr ⟨x,l,u,p,h⟩)))
    · have c:=(f.read _ t).mpr p
      exact no (.inr ⟨i,t,(trial_ok f.ms (by omega) t w A).mpr
        ⟨c,(next p (toSlot lo hy f t c)).mp h⟩⟩)
    have c:=(f.high _ t).mpr p
    exact no (.inl (.inr ⟨j,t,by rw [ite_eq_left c];exact (next p (toUpper lo f t c)).mp h⟩))

#print axioms descent
end
end Interval.Eight.Frost
