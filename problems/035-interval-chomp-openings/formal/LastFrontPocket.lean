import LastFrontMarks
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t x z : Nat} {P : Board}

structure Pocket (a c m i j h : Nat) (P : Board) : Prop where
  board : Current a c (2*m) m P
  bound : i<m-2
  le : h≤i
  lt : j<h
  low : ∀ t,t<h → P t
  miss : ¬P h
  hit : P (a+j)
  beforeW : ∀ t,t<j → ¬P (a+t)
  cap : ∀ x,P x → x<a+h ∨ 2*a-m+i≤x ∧ x<2*a+i
  quiet : ¬wake a (2*m) m P

theorem lone.silent (q : lone a m P) : ¬wake a (2*m) m P := by
  simp only [wake,shallow,Wn]
  rintro ⟨z,l,u,_,b⟩
  rw [popSingle (x:=a) (by omega) (by omega) q.1 (by
    intro i l u h
    by_cases d : i=a
    · exact d
    exact False.elim (q.2 (i-a) (by omega) (by omega) (by rwa [show a+(i-a)=i by omega])))] at b
  omega

theorem shortLone (l : 0<h) (u : h<m-2) (low : ∀ t,t<h → P t)
    (last : ∀ t,h≤t → t<m-1 → ¬P (a+t)) (no : ¬P (a-1))
    (q : ¬wake a (2*m) m P) : lone a m P := by
  have o : ∀ t, 1≤t → t≤h → pop P a (a+t)%2=1 := by
    intro t f g
    have b : ¬pop P a (a+t)%2=0 := by
      intro b
      apply q
      refine ⟨t,f,by omega,?_⟩
      simp only [shallow,lead,J,bit0 no,Wn]
      rw [popfull (fun j _ k=>low j (by omega))]
      exact ⟨by omega,b⟩
    omega
  constructor
  · apply Classical.byContradiction
    intro p
    have f := o 1 (by omega) (by omega)
    rw [pop0 (fun j l u=>by rw [show j=a by omega];exact p)] at f
    omega
  intro j v w p
  by_cases g : h≤j
  · exact last j g w p
  have f := o (j+1) (by omega) (by omega)
  rw [show a+(j+1)=a+j+1 by omega,pop,ite_eq_left (show a≤a+j by omega),bit1 p] at f
  have := o j v (by omega)
  omega

namespace Pocket
variable (e : Edge a c m) (b : Pocket a c m i j h P)
include e b

theorem last : ∀ t,h≤t → t<m-1 → ¬P (a+t) := by
  have := e.eq
  intro t _ _ p
  have := b.cap _ p
  omega

theorem hole (pin : P (a-1)) : Hole a m h P :=
  ⟨Nat.lt_of_le_of_lt b.le b.bound,b.low,b.miss,pin,b.last e⟩

theorem odd (pin : P (a-1)) : Wn a P 0 h%2=1 := by
  have n := mt (b.hole e pin).test.mpr b.quiet
  omega

theorem absent (pin : ¬P (a-1)) : j=0 ∧ lone a m P := by
  have := b.lt; have := b.le; have := b.bound
  have l := shortLone (by omega) (h:=h) (by omega) b.low (b.last e) pin b.quiet
  refine ⟨?_,l⟩
  by_cases f : j=0
  · exact f
  exact False.elim (b.beforeW 0 (by omega) l.1)

theorem dropZero (pin : ¬P (a-1)) : wake a (2*m) m (cut a c P 0) := by
  have := b.le; have := b.lt; have := b.bound; have := e.eq; have := e.cm
  have nc : ¬cut a c P 0 h := fun t=>b.miss t.1
  have live : pop (cut a c P 0) 0 h + 1 = pop P 0 h :=
    popDrop (x:=0) (by omega) (by omega) (b.low _ (by omega))
      (fun i _ _=>and_congr_right fun _=>by unfold D;omega)
  rw [popfull (fun t _ l=>b.low t l)] at live
  refine ⟨h+1,by omega,by omega,?_⟩
  simp only [shallow,lead,J,bit0 (show ¬cut a c P 0 (a-1) from fun t=>pin t.1),Wn]
  rw [show min (h+1) (m-2)=h+1 by omega,pop,ite_eq_left (Nat.zero_le h),bit0 nc,
    pop0 (l:=a+0) (r:=a+(h+1)) (fun z _ _ w=>w.2 (by unfold D; omega))]
  exact ⟨by omega,rfl⟩

theorem above (u : x<m-2) (safe : ¬wake a (2*m) m (cut a c P x)) : j<x := by
  by_cases pin : P (a-1)
  · by_cases k : j<x
    · exact k
    apply False.elim
    apply safe
    rw [second e (b.hole e pin) u,Wn,pop0]
    intro t l r p
    exact b.beforeW (t-a) (by omega) (by rwa [show a+(t-a)=t by omega])
  have := (b.absent e pin).1
  have n : x≠0 := fun v=>safe (v.symm ▸ b.dropZero e pin)
  omega

theorem banW (l : a≤x) (u : x<a+h) (p : P x) : wake a (2*m) m (cut a c P x) := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  by_cases pin : P (a-1)
  · rw [show x=a+(x-a) by omega]
    exact (takeW e (b.hole e pin) (j:=x-a) (by omega)
      (by rwa [show a+(x-a)=x by omega])).mpr (b.odd e pin)
  have d := (b.absent e pin).2
  have r : x=a := by
    by_cases f : x=a
    · exact f
    exact False.elim (d.2 (x-a) (by omega) (by omega) (by rwa [show a+(x-a)=x by omega]))
  subst x
  apply Classical.byContradiction
  intro n
  have w := shortLone (a:=a) (m:=m) (h:=h) (P:=cut a c P a) (by omega) (by omega)
    (fun t l=>⟨b.low t l,by unfold D;omega⟩)
    (fun t l u g=>b.last e t l u g.1) (fun g=>pin g.1) n
  exact w.1.2 (.inl rfl)

theorem banJ (safe : ¬wake a (2*m) m (cut a c P (a-1))) : j=0 := by
  have := b.lt; have := b.le; have := b.bound; have := e.eq
  have w := shortLone (a:=a) (m:=m) (h:=h) (P:=cut a c P (a-1)) (by omega) (by omega)
    (fun t l=>⟨b.low t l,by unfold D;omega⟩)
    (fun t l u g=>b.last e t l u g.1) (fun g=>g.2 (.inl rfl)) safe
  by_cases k : j=0
  · exact k
  exact False.elim (b.beforeW 0 (by omega) w.1.1)
end Pocket
end
end EvenG.LastFront
