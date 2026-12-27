import EightHeadNextFilter
import EightHeadShift
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem moves (lo:31≤a) (v:View a (slide a allPts P) m) (law:Law a)
    (lh:∀ x,x<7 → Stage a (cut a 8 P x))
    (hh:pop P (a+6) (a+(a-16))=0 → ∀ x,a-2≤x → x<a → Stage a (cut a 8 P x))
    (count:pop P 0 a%2=0) (fill:∀ x,x<a→track a x→P x) :
    gTrig a (slide a allPts P) ↔
      ((∃ x,x<7 ∧ goodAt a 8 (Fedge a) P x) ∨
       (pop P (a+6) (a+(a-16))=0 ∧ ∃ x,a-2≤x ∧ x<a ∧ goodAt a 8 (Fedge a) P x)) := by
  rw [gTrig_read v, Head.shift, Head.shift, lowGate,highGate,some_eq,some_eq]
  apply or_congr
  · apply exists_congr;intro x;apply and_congr_right;intro t
    have p:=fill x (by omega) (.inl (by omega))
    have :=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) (by omega:x<a) p
    rw [sieve_read _ _ v.small (by omega),goodAt,and_iff_right p,
      law (lh x t) (view_low lo v t),east_low lo t,
      ledger_eq (e:=0) (e':=0) (n:=pop (cut a 8 P x) 0 a) (n':=1) rfl (by omega)]
  apply and_congr_right;intro t
  have hit (j) (u:j<2) :
      (sieve (highKeep (5+j)) (ledger (east a P) 1) 19).testBit m ↔
      goodAt a 8 (Fedge a) P (a-7+(5+j)) := by
    have p:=fill (a-7+(5+j)) (by omega) (.inr (by omega))
    have :=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) (by omega:a-7+(5+j)<a) p
    rw [sieve_read _ _ v.small (by omega),goodAt,and_iff_right p,
      law (hh t _ (by omega) (by omega)) (view_high lo v (by omega) (by omega)),east_high lo (by omega) (by omega),
      ledger_eq (e:=east a P) (e':=east a P) (n:=pop (cut a 8 P (a-7+(5+j))) 0 a) (n':=1) rfl (by omega)]
  constructor
  · rintro ⟨j,u,w⟩
    exact ⟨a-7+(5+j),by omega,by omega,(hit j u).mp w⟩
  rintro ⟨x,i,j,w⟩
  exact ⟨x-(a-2),by omega,(hit _ (by omega)).mpr (by rwa [show a-7+(5+(x-(a-2)))=x by omega])⟩

#print axioms moves
end
end Interval.Eight.Next
