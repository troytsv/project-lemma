import Eight29Mask
import Eight29Projection
namespace Eight29
open Interval
set_option maxHeartbeats 500000
set_option maxRecDepth 1600

def before (x d:Nat) (P:Board) := ∃ y, y<x+d ∧ goodAt 29 8 off P y
def prior (B:Book) (x d n u:Nat) (Q:Board) :=
  ∀ P v, Fits x P v → agrees x d Q P → (val B v n u ↔ before x d P)

variable {B:Book} {Q P R:Board} {n x d b u w i:Nat} {v:Word}

theorem agrees.refl : agrees x d P P := fun _ _=>Iff.rfl

theorem agrees.pre (a:agrees x d Q P) (b:agrees x (d+1) P R) : agrees x d Q R :=
  fun z l=>(b z (by omega)).trans (a z l)

theorem agrees.atNext (b:agrees x (d+1) P R) : R (x+d) ↔ P (x+d) :=
  b _ (by omega)

theorem agrees.erase (a:agrees x d Q P) : agrees x d Q (cut 29 8 P (x+d)) := by
  intro z l
  rw [cut,and_iff_left (by unfold D;omega)]
  exact a z l

theorem before.succ :
    before x (d+1) P ↔ before x d P ∨ goodAt 29 8 off P (x+d) := by
  constructor
  · rintro ⟨z,l,g⟩
    by_cases p:z=x+d
    · exact .inr (p ▸ g)
    · exact .inl ⟨z,by omega,g⟩
  · rintro (⟨z,l,g⟩|g)
    · exact ⟨z,by omega,g⟩
    · exact ⟨_,by omega,g⟩

theorem prior.defeat (bad:prior B x d n 1 Q) (s:Sane B) (fit:Fits x P v) (a:agrees x d Q P) :
    Loss 29 8 off P ↔ val B v n 0 := by
  obtain ⟨z,_,g⟩:=(bad P v fit a).mp (s.one v n)
  exact iff_of_false (fun l=>(recursion.mp l).2 ⟨z,g⟩) (s.zero _ _)

theorem prior.pass (early:prior B x d (n+1) u Q) (a:agrees x d Q P)
    (p:¬P (x+d)) {k:Nat}
    (eq:∀ R t, Fits x R t → agrees x d Q R → ¬R (x+d) → turn B (57-n) u (t (57-n))=k) :
    prior B x (d+1) n k P := by
  intro R t f same
  have l:=a.pre same
  have h:=early R t f l
  have m:¬R (x+d) := fun w=>p (same.atNext.mp w)
  rw [val,eq R t f l m] at h
  rw [h,before.succ]
  exact (or_iff_left (fun r=>m r.1)).symm

theorem val.erase (v:Word) (h:d<58-n) (B:Book) (u:Nat) :
    val B (shut v d) n u ↔ val B v n u := by
  induction n generalizing u with
  | zero=>exact Iff.rfl
  | succ n ih =>
    rw [val,val,shut,ite_eq_right (show 57-n≠d by omega)]
    exact ih (by omega) _

theorem prior.add {U:Nat→Book} {L:Sheet} {l k z:Nat}
    (c:Checked U x L) (early:prior (U x) x d (n+1) u Q)
    (a:agrees x d Q P) (p:P (x+d)) (g:gap d)
    (hd:d=57-n) (lim:n<57)
    (z0:join (L.A (jump (d+1))) (digit ((U x).T d) (2*u+1)) l k z=true)
    (low:∀ R t, Fits x R t → agrees x d Q R → ¬R (x+d) →
      (Loss 29 8 off R ↔ val (U x) t n l)) :
    prior (U x) x (d+1) n k P := by
  intro R t f same
  have s:=a.pre same
  have h:=early R t f s
  have r:=same.atNext.mpr p
  rw [val,←hd,(f.right r).2.1,turn,ite_eq_left g] at h
  have b:=low _ _ (f.silence r) s.erase (fun m=>m.2 (.inl rfl))
  rw [val.erase t (by omega)] at b
  rw [show d+1=58-n by omega] at z0
  rw [c.orVal t (by omega) z0,before.succ,goodAt,and_iff_right r,b]
  exact or_congr h Iff.rfl

theorem prior.finish (early:prior B x 58 0 0 Q) (fit:Fits x P v) (a:agrees x 58 Q P) :
    Loss 29 8 off P ↔ val B v 0 1 := by
  refine iff_of_true ?_ rfl
  rw [recursion]
  refine ⟨fun h=>h,?_⟩
  rintro ⟨z,g⟩
  have h:=(early P v fit a).mpr ⟨z,fit.bound g.1,g⟩
  exact Nat.zero_ne_one h

end Eight29
