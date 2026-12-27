import Menu
import GeneratorWindow
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}

open Gap
variable {x y z b e : Nat}

structure Room (a c : Nat) : Prop where
  oc : c%2=1
  oa : a%2=1
  three : 3≤c
  big : 2*c<a

theorem Room.reg (m : Room a c) : Region a c := by
  obtain ⟨_,_,_,_⟩ := m
  exact ⟨by omega,by omega,by omega⟩

theorem Answer.real (h : Answer a c x y) (r : Region a c) (p : 0<x) :
    goodAt a c off (cut a c (Physical.Board a c) x) y := by
  obtain ⟨q,b,w⟩ := h
  have z : remaining a c (remaining a c (S a c) x) y 0 :=
    ⟨⟨.empty,by rintro ⟨_,_,_⟩;omega⟩,by rintro ⟨_,_,_⟩;omega⟩
  have t := (represent r z).mp w
  rw [del r,del r] at t
  rw [del r] at b
  have e : Physical.positive (cut a c (cut a c (S a c) x) y) =
      cut a c (cut a c (Physical.Board a c) x) y := by
    funext j; apply propext
    unfold Physical.positive cut Physical.Board
    rw [Physical.monoid r.2.1,and_assoc,and_assoc,and_assoc]
  rw [e] at t
  exact ⟨⟨⟨q,(Physical.monoid r.2.1).mp b.1⟩,b.2⟩,t⟩

theorem Room.upper (m : Room a c) (b : 2*a≤x) : Physical.Board a c x :=
  ⟨by have := m.three;have := m.big;omega,
    (Physical.monoid m.reg.2.1).mp ((member m.reg _).mpr (.inr (.inr b)))⟩

theorem Room.gen (m : Room a c) (b : j+c≤a) : Physical.Board a c (a+j) :=
  (contact m.reg (whole ..) b).1

theorem Room.kind (m : Room a c) (p : Physical.Board a c y) :
    (a≤y ∧ y+c≤2*a) ∨ 2*a≤y := by
  have e := (member m.reg y).mp ((Physical.monoid m.reg.2.1).mpr p.2)
  have := p.1;omega

theorem Room.press (m : Room a c) (f : Front a c (Physical.Board a c) (2*a) P)
    (i : Nat) (b : i+c≤a)
    (m0 : pop P (2*a) (2*a+i)%2=0)
    (n0 : pop P (3*a-c+i+1) (3*a)%2=0)
    (z0 : pop P (max (3*a) (3*a+i+1-c)) (3*a+i)%2=0) : ¬Loss a c off P := by
  obtain ⟨q,s,l⟩ := contact m.reg f b
  obtain ⟨p,u,v⟩ := counts (P:=P) m.reg b
  intro t
  apply (recursion.mp t).2
  refine ⟨a+i,q,(result s).mpr (.inl ?_)⟩
  have := m.oa; have := m.oc; have := m.three;have := m.big
  unfold Even;omega

theorem popAll (e : (u-t)%2=0) (p : ∀ z, t≤z → z<u → P z) :
    pop P t u%2=0 := by rw [popfull p,e]

theorem popOne (e : (u-t)%2=1) (g : t≤x) (h : x<u)
    (p : ∀ z, t≤z → z<u → (P z ↔ z≠x)) : pop P t u%2=0 := by
  have d := popDrop (Q:=P) (P:=Interval.allPts) g h (show Interval.allPts x from trivial)
    (fun z i j => by simpa only [Interval.allPts,true_and] using p z i j)
  rw [popfull (P:=Interval.allPts) (by intros;trivial)] at d
  omega


end
end Twins
