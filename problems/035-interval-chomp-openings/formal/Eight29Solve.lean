import Eight29Induct
namespace Eight29
open Interval
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

variable {U:Nat→Book} {L:Sheet} {x:Nat}

theorem Checked.game (c:Checked U x L) {n:Nat} (limit:n≤57)
    {b u w i:Nat} {Q P:Board} {v:Word}
    (s:step (58-n) (L.S (jump (58-n))) b u w i=true)
    (m:mask x (58-n) b Q) (early:prior (U x) x (58-n) n u Q)
    (fit:Fits x P v) (a:agrees x (58-n) Q P) :
    Loss 29 8 off P ↔ val (U x) v n w := by
  induction n generalizing b u w i P v Q with
  | zero =>
    unfold step at s
    split at s
    · rename_i u1
      have w0 := eq_of_beq s
      subst u w
      exact early.defeat c.sane fit a
    · rw [ite_eq_left (show 58-0=58 from rfl),Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at s
      rcases s with ⟨rfl,rfl⟩
      exact early.finish fit a
  | succ n ih =>
    let d:=57-n
    have lo : 1≤d := by omega
    have hi : d≤57 := by omega
    rw [show 58-(n+1)=d by omega] at s m early a
    unfold step at s
    split at s
    · rename_i u1
      have w0:=eq_of_beq s
      subst u w
      exact early.defeat c.sane fit a
    rw [ite_eq_right (show d≠58 by omega)] at s
    have recd:58-n=d+1:=by omega
    rw [recd] at ih
    rw [val]
    by_cases g:gap d
    · rw [jumpGap g] at s
      obtain ⟨i0,rfl,rfl,rfl⟩:=getRef s
      have bound:=digitSmall (L.S d) 0
      have check:=((c.body d i (by omega) (by omega) (by omega)).2 g).2.2 i0
      let t:=row 112 (L.S d) i
      let b:=digit t 0
      let u:=digit t 1
      let w:=digit t 2
      let T:=(U x).T d
      change Loss 29 8 off P ↔ val (U x) v n (turn (U x) d w (v d))
      rw [turn,ite_eq_left g]
      by_cases act:active x d b
      · rw [solve,ite_eq_left act,Bool.and_eq_true,Bool.and_eq_true] at check
        have down : ∀ R t, Fits x R t → agrees x d Q R → ¬R (x+d) →
            (Loss 29 8 off R ↔ val (U x) t n (digit T (2*w))) := by
          intro R t f al gone
          refine ih (by omega) check.1.1 (m.erase al act.1 gone)
              (early.pass al gone ?_) f agrees.refl
          intro S s e ss no
          have eq:s d=false:=by
            cases h:s d
            · rfl
            · exact False.elim (no ((e.enabled ss m g).2 ⟨act,h⟩))
          change turn (U x) d u (s d)=_
          rw [turn,ite_eq_left g,eq];rfl
        cases bit:v d
        · exact down P v fit a (fun p=>Bool.false_ne_true (bit.symm.trans (fit.right p).2.1))
        · have p:=(fit.enabled a m g).mpr ⟨act,bit⟩
          exact ih (by omega) check.2 (m.next a (fun _=>.inl p))
            (early.add c a p g rfl (by omega) check.1.2 down) fit agrees.refl
      · rw [solve,ite_eq_right act,Bool.and_eq_true,Bool.and_eq_true] at check
        have p:¬P (x+d) := fun p=>act ((fit.enabled a m g).mp p).1
        have age := m.next a (fun f=>.inr (show 29≤d by
          by_cases e:d<51
          · exact False.elim (act ⟨f,.inl e⟩)
          omega))
        have r:prior (U x) x (d+1) n (digit T (2*u)) P := by
          refine early.pass a p ?_
          intro S s _ _ _
          change turn (U x) d u (s d)=_
          rw [turn,ite_eq_left g]
          cases s d
          · rfl
          · exact (eq_of_beq check.1.1).symm
        have eq:digit T (2*w+(v d).toNat)=digit T (2*w):=by
          cases v d
          · rfl
          · exact (eq_of_beq check.1.2).symm
        rw [eq]
        exact ih (by omega) check.2 age r fit agrees.refl
    · have p:¬P (x+d) := fun p=>g (fit.right p).1
      rw [jumpSkip lo hi g] at s
      have age:=m.next a (fun _=>.inr (by unfold gap at g;omega))
      rw [turn,ite_eq_right g]
      refine ih (by omega) (i:=i) (u:=u) ?_ age (early.pass a p ?_) fit agrees.refl
      · unfold step
        rw [ite_eq_right (show d+1≠58 by unfold gap at g;omega)]
        split
        · contradiction
        · exact s
      · intro S t _ _ _
        rw [turn,ite_eq_right g]

end Eight29
