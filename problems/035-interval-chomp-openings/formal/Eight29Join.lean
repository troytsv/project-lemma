import Eight29Basis
namespace Eight29
set_option maxHeartbeats 350000
set_option maxRecDepth 1500

variable {U:Nat→Book} {x d:Nat} {L:Sheet}

theorem Checked.orVal (c:Checked U x L) (v:Word) {n u w z i:Nat} (h:n≤57)
    (p:join (L.A (jump (58-n))) u w z i=true) :
    val (U x) v n z ↔ val (U x) v n u ∨ val (U x) v n w := by
  induction n generalizing u w z i with
  | zero =>
    simp only [Nat.sub_zero,show jump 58=58 by decide] at p
    have e:=c.term.1
    simp only [join,ref3,e,Nat.not_lt_zero,decide_false,Bool.false_and] at p
    simp only [val]
    split at p
    · have := eq_of_beq p; omega
    split at p
    · have := eq_of_beq p; omega
    split at p
    · have := eq_of_beq p; omega
    contradiction
  | succ n ih =>
    let d := 57-n
    have lo : 1≤d := by omega
    have hi : d≤57 := Nat.sub_le _ _
    rw [show 58-(n+1)=d by omega] at p
    have recd : 58-n=d+1 := by omega
    rw [val,val,val]
    by_cases g : gap d
    · rw [jumpGap g] at p
      unfold join at p
      split at p
      · rename_i h0
        have hn := c.sane.zero v (n+1)
        rw [val] at hn
        simp only [beq_iff_eq] at p
        simp only [h0,p,hn,false_or]
      split at p
      · rename_i h0
        have hn:=c.sane.zero v (n+1)
        rw [val] at hn
        simp only [beq_iff_eq] at p
        rcases h0 with rfl|rfl <;> simp [p,hn]
      split at p
      · rename_i h0
        have hn:=c.sane.one v (n+1)
        rw [val] at hn
        simp only [beq_iff_eq] at p
        rcases h0 with rfl|rfl <;> simp [p,hn]
      obtain ⟨i0,rfl,rfl,rfl⟩:=getRef p
      have bound := digitSmall (L.A d) 0
      have a := ((c.body d i (by omega) (by omega) (by omega)).2 g).2.1 i0
      rw [gate,Bool.and_eq_true] at a
      have le : n≤57 := by omega
      simp only [recd] at ih
      cases v (57-n)
      · simpa only [turn,show gap (57-n) from g, ↓reduceIte,Bool.toNat_false,Nat.add_zero] using ih le a.1
      · simpa only [turn,show gap (57-n) from g, ↓reduceIte,Bool.toNat_true] using ih le a.2
    · rw [jumpSkip lo hi g,←recd] at p
      simpa only [turn,show ¬gap (57-n) from g, ↓reduceIte] using ih (by omega) p

def project (t:Nat) (v:Word) (i:Nat) :=
  decide (i<t) || (decide (gap (i-t)) && v (i-t))

theorem seek (B:Book) (v:Word) (k i:Nat) (hi:i≤57)
    (agree:∀ j,1≤j→j≤i→v j=decide (j<k)) :
    val B v 57 B.root ↔ val B v (57-i) (start B k i) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [ih (by omega) (fun j l u=>agree j l (by omega))]
    rw [show 57-i=57-(i+1)+1 by omega,val,show 57-(57-(i+1))=i+1 by omega]
    rw [agree _ (by omega) (by omega),start]

theorem shiftVal (B:Book) (v:Word) {n t u:Nat} (hi:n<57) :
    val B (project t v) (n+1-t) u ↔
    val B (project t v) (n-t) (turn B (57-n+t) u (if gap (57-n) then v (57-n) else false)) := by
  by_cases ok : t≤n
  · rw [show n+1-t=n-t+1 by omega,val,show 57-(n-t)=57-n+t by omega]
    simp only [project,Nat.add_sub_cancel,show ¬57-n+t<t by omega,decide_false,Bool.false_or]
    split <;> rename_i g <;> simp [g]
  · have ng : ¬gap (57-n+t) := by unfold gap; omega
    rw [show n+1-t=0 by omega,show n-t=0 by omega,turn,ite_eq_right ng]

theorem Checked.projection (c:Checked U x L) (v:Word) {n t u w i:Nat}
    (old:Sane (U (x-t))) (h:n≤57) (p:link (L.P (58-n)) t u w i=true) :
    val (U x) v n w ↔ val (U (x-t)) (project t v) (n-t) u := by
  induction n generalizing u w i with
  | zero =>
    simp only [link,ref3,Nat.sub_zero,c.term.2,Nat.not_lt_zero,decide_false,Bool.false_and] at p
    split at p
    · rw [←eq_of_beq p,Nat.zero_sub,val,val]
    · contradiction
  | succ n ih =>
    unfold link at p
    split at p
    · rename_i lt
      have eq := eq_of_beq p
      rw [←eq]
      rcases (by omega:u=0∨u=1) with rfl|rfl
      · exact iff_of_false (c.sane.zero _ _) (old.zero _ _)
      · exact iff_of_true (c.sane.one _ _) (old.one _ _)
    rw [show 58-(n+1)=57-n by omega] at p
    obtain ⟨i0,et,rfl,rfl⟩:=getRef p
    let d := 57-n
    have lo : 1≤d := by omega
    have hi : d≤57 := by omega
    have bound:=digitSmall (L.P d) 0
    change i<digit (L.P d) 0 at i0
    have a:=(c.body d i (by omega) (by omega) (by omega)).1 i0
    simp only [pull,Bool.and_eq_true,show digit (row 80 (L.P d) i) 0=t from et.symm] at a
    rw [val,shiftVal _ _ (by omega)]
    have le : n≤57 := by omega
    rw [show 58-n=d+1 by omega] at ih
    by_cases g:gap d
    · rw [ite_eq_left g] at a
      rw [ite_eq_left g]
      cases v (57-n)
      · exact ih le a.1
      · exact ih le a.2
    · rw [ite_eq_right g]
      simpa only [turn,show ¬gap (57-n) from g, g,↓reduceIte] using ih le a.1

end Eight29
