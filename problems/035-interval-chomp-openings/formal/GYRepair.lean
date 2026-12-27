import GYChoice
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

def shelter (a c r d m : Nat) (P : Board) :=
  Stage a c r d P ∧ hush a c d m P ∧ left a P (m-1)%2=0 ∧
    bs a P 0 a%2=0 ∧ cs a P 0 a%2=0

theorem Stage.repair (f : Stage a c r d P) (g : F a c r d m s) (k : hush a c d m P)
    (bad : bs a P 0 a%2=1 ∨ left a P (m-1)%2=0 ∧ cs a P 0 a%2=1) :
    ∃ y, P y ∧ shelter a c r d m (cut a c P y) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  by_cases o : bs a P 0 a%2=1
  · obtain ⟨j,l,p,t,e,w,v⟩ := f.select g o
    have b := dropB (c:=c) l p
    have u := f.far j l p
    refine ⟨_,p,f.up g (by omega),hushAfter g f k (by omega) ?_,e,by omega,by omega⟩
    intro i h q z
    have r0 : i≤j := Nat.le_of_not_gt fun s=>by have := w i h s; omega
    have r1 : j<r+i := by
      apply Nat.lt_of_not_ge; intro y
      have := v i y; omega
    unfold D; omega
  obtain ⟨h,z⟩ := bad.resolve_left o
  obtain ⟨j,_,l,p⟩ := popPoint (show pop (C a P) 0 a≠0 by unfold cs at z; omega)
  have e : left a (cut a c P (2*a+j)) (m-1)=left a P (m-1) :=
    popEq fun _ _ h=>skipC (by omega) (by omega)
  have := keepB (a:=a) (P:=P) (c:=c) (x:=2*a+j) (by omega)
  have := changeC (c:=c) l p
  exact ⟨_,p,f.up g (by omega),vanish g f k (by omega) p,by omega,by omega,by omega⟩

theorem shelterLoss (g : F a c r d m s) (h : shelter a c r d m P) :
    lost a c d m P := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine closeFamily (I:=shelter a c r d m) h ⟨3*a,fun _ p=>h.1.lim p⟩
    (fun Q k=>shut (i:=m-1) (by omega) (by omega) (k.1.base _ (by omega))) ?_
  rintro Q ⟨f,k,l,e,t⟩ x w
  by_cases b : x<a
  · by_cases u : x≤d+1
    · exact False.elim (k _ u w)
    have v : a-3≤x := (f.row.1 _ w.1).resolve_left (by omega)
    exact False.elim ((recursion.mp w.2).2 ⟨_,f.replyEnd g l v b w.1⟩)
  have y := f.up g (x:=x) (by omega)
  have quiet : hush a c d m (cut a c Q x) := fun i _ z=>(recursion.mp w.2).2 ⟨i,z⟩
  apply y.repair g quiet
  by_cases u : x<2*a
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    have z := dropB (a:=a) (x:=i) (P:=Q) (c:=c) (by omega) w.1; omega
  have := f.lim w.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have s0 : left a (cut a c Q (2*a+i)) (m-1)=left a Q (m-1) :=
    popEq fun _ _ h=>skipC (by omega) (by omega)
  have := changeC (a:=a) (x:=i) (P:=Q) (c:=c) (by omega) w.1; omega

#print axioms shelterLoss

end
end EvenG
