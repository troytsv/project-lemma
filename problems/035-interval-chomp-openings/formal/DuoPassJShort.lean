import DuoPassJMachine
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

namespace Word

theorem shift (b d : Bool) : (broken b).active=openAt (form d (!b)) (form d true) first 7 := by
  cases b <;> cases d <;> decide +kernel

theorem check (s : Bounds a c k m) (f : Short a c P) (q : P (3*a+2))
    (late : Bool) (l : 3≤j) (u : j+3≤m) (o : j%2=1)
    (low : ¬P (3*a+j)) (next : P (3*a+(j+1)))
    (pair : ∀ z, 3≤z → z+3≤m → z%2=1 → z≠j → (P (3*a+z) ↔ P (3*a+z+1)))
    (mid : ∀ z, m<z → z≤k → P (3*a+z))
    (hi : ∀ z, 1≤z → z<m → (P (3*a+k+z) ↔ z≠j+1 ∨ late=true))
    (dif : P (4*a) ↔ ¬P (3*a+k+m))
    (v : late=false → (P (3*a+(m-1)) ↔ P (3*a+m)))
    (g : late=true → ¬P (4*a) ∧ ¬P (3*a+(m-1)) ∧ P (3*a+m) ∧
      ∃ y, j<y ∧ y+2≤m ∧ y%2=0 ∧ ¬P (3*a+y)) : Loss a c off P := by
  obtain ⟨f,q0,q1,top⟩:=f
  have :=s.sum;have :=s.offset;have :=s.e;have :=s.w;have :=s.l;have :=s.odd
  have no : pop (CrestPass.hole a P) (m+1) (k+1)=0 :=
    pop0 (fun z l u h=>h (mid z (by omega) (by omega)))
  refine readBoard s.toSize s.e (by omega) f q0 top (by omega) ?_
  intro n r e h _
  rw [no] at h
  simp [rim] at h;subst r
  let F := joint a k P
  have jointEq (x) (l : 1≤x) (u : x≤m) :
      F x=form (ink P (3*a+x)) (ink P (3*a+k+x)) := by
    unfold F joint form
    rw [onB.mpr (f.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+x) (by omega) (by omega))]
  have small (x) (l' : 1≤x) (u' : x<m) :
      F x=form (F x).q (decide (x≠j+1 ∨ late=true)) := by
    apply (jointEq x l' (by omega)).trans
    change form _ _ = form (ink P _) _
    unfold ink
    rw [propext (hi _ l' u')]
    by_cases hh : x≠j+1 ∨ late=true <;> simp [hh]
  have p (y) (l : 3≤y) (u : y≤3+2*n) (o : y%2=1) :
      if y=j then (F y).q=false ∧ (F (y+1)).q=true else (F y).q=(F (y+1)).q := by
    split
    · subst y;exact ⟨offB.mpr low,onB.mpr next⟩
    change ink P (3*a+y)=ink P (3*a+(y+1))
    rw [←Nat.add_assoc];unfold ink;rw [propext (pair y l (by omega) o (by assumption))]
  have go (z : Stamp) (i : z∈pool) (pr : z.prev=(F (3+2*n+1)).q)
      (ph : phase F late j (3+2*n) z.debt)
      (tip : z.tip=ink P (4*a)) (op : z.active=header n F 7) :
      CrestRead.inside F ⟨true,true,ink P (4*a)⟩ n (header n F 7)=1 := by
    rw [←op,←tip]
    refine run F j late l o ?_ ?_ n z (fun y l u=>small y (by omega) (by omega)) p i pr ph
    · rw [jointEq 1 (by omega) (by omega),offB.mpr q1,onB.mpr ((hi _ (by omega) (by omega)).mpr (.inl (by omega)))];rfl
    · rw [jointEq 2 (by omega) (by omega),onB.mpr q,onB.mpr ((hi _ (by omega) (by omega)).mpr (.inl (by omega)))];rfl
  let b := ink P (4*a)
  have top1 : F m=form (ink P (3*a+m)) (!b) := by
    rw [jointEq m (by omega) (by omega)]
    unfold b;cases h : ink P (3*a+m)
    all_goals
      cases t : ink P (3*a+k+m)
      · rw [onB.mpr (dif.mpr (offB.mp t))];rfl
      rw [offB.mpr (fun u=>dif.mp u (onB.mp t))];rfl
  have top2 : F (3+2*n+2)=form (ink P (3*a+(m-1))) true := by
    rw [jointEq _ (by omega) (by omega),onB.mpr ((hi _ (by omega) (by omega)).mpr (.inl (by omega))),
      show 3+2*n+2=m-1 by omega]
  let z := (F (3+2*n+1)).q
  have top3 := small (3+2*n+1) (by omega) (by omega)
  cases late with
  | true =>
    obtain ⟨a0,b0,c0,y,yl,yu,ye,ny⟩:=g rfl
    rw [decide_eq_true (Or.inr rfl)] at top3
    refine go (branch z) (fromBranch z) rfl ?_ (offB.mpr a0).symm ?_
    · change phase F true j (3+2*n) (if z then 3 else 4)
      split
      · rename_i z'
        refine .inr (.inr (.inr (.inr ⟨rfl,rfl,y,yl,?_,offB.mpr ny⟩)))
        have g : y≠3+2*n+1 := by
          intro aq;subst y;exact ny (onB.mp z')
        omega
      exact .inr (.inr (.inr (.inl ⟨rfl,by omega,rfl⟩)))
    rw [header,e,top1,top2,top3,offB.mpr b0,onB.mpr c0,show b=false from offB.mpr a0];rfl
  | false =>
    have same : ink P (3*a+(m-1))=ink P (3*a+m) := by unfold ink;rw [propext (v rfl)]
    by_cases eq : j=3+2*n
    · rw [decide_eq_false (show ¬ (3+2*n+1≠j+1 ∨ false=true) by simp [eq])] at top3
      have nx : (F (3+2*n+1)).q=true := by rw [←eq];exact onB.mpr next
      refine go (broken b) (fromBroken b) nx.symm (.inr (.inl ⟨rfl,eq.symm⟩)) rfl ?_
      rw [header,e,top1,top2,top3,nx,same];exact shift _ _
    rw [decide_eq_true (Or.inl (show 3+2*n+1≠j+1 by omega))] at top3
    refine go (root b (ink P (3*a+m)) z) (fromRoot _ _ _) rfl (.inr (.inr (.inl ⟨rfl,by omega,rfl⟩))) rfl ?_
    rw [header,e,top1,top2,top3,same];rfl

#print axioms check
end Word

end
end Screen.DuoPass.Y.Jump

