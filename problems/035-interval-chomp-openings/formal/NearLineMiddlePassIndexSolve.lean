import NearLineMiddlePassIndexBeg
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Face (a c i n : Nat) (P : Board) : Prop extends Scar a c i P where
  tip : i=a-4 → P (4*a-5)
  stamp : Stamp a c P n
  even : E a P%2=0

def Law (a c i n : Nat) := ∀ {P}, Face a c i n P → Loss a c off P

def Quiet (a c : Nat) (P : Board) (x : Nat) := ¬goodAt a c off P x

structure Ends (a c : Nat) (P : Board) : Prop where
  z : Quiet a c P (3*a-3)
  y : Quiet a c P (3*a-2)
  x : Quiet a c P (3*a-1)
  o : Quiet a c P (3*a)
  p : Quiet a c P (3*a+(c-2))

theorem solve (s : Size a c) (dp : on n .p)
    (g : on n .z → k a c<i) (o : on n .o → on n .x)
    (c1 : ∀ {P}, Face a c i n P → ¬P (3*a) → Quiet a c P (2*a+1))
    (last : ∀ {P}, Face a c i n P → i=a-4 → Quiet a c P (4*a-5))
    (ends : ∀ {P}, Face a c i n P → Ends a c P) : Law a c i n := by
  have := s.width;have := s.offset
  intro P f
  induction h : E a P using Nat.strongRecOn generalizing P with
  | ind b ih =>
    have p : P (3*a+(c-2)) := f.stamp.has .p dp
    have := f.hi
    apply recursion.mpr;refine ⟨id,?_⟩
    rintro ⟨x,w⟩
    by_cases t : 4*a≤x
    · have tx := f.roof _ w.1
      obtain ⟨y,j,v,q,ne⟩ := popOther t (by omega : x<5*a) w.1 f.even
      have ty := f.roof _ q
      have cnt := duoCount (a:=a) w.1 q (Ne.symm ne) t (by omega : x<5*a) j v (by omega) c
      let Q := duo a c P x y
      have u : E a Q+2=E a P := cnt
      have m := Live.play s (Live.play s (show Live a c i P from ⟨f.toScar,f.tip⟩)
        (.inr (.inr t))) (.inr (.inr j))
      have z : Face a c i n Q :=
        ⟨m.1,m.2,(f.stamp.cutE s t).cutE s j,by have := f.even;omega⟩
      exact refute (both w.1 q (Ne.symm ne) (by omega) (by omega) (ih (E a Q) (by omega) z rfl)).1 w
    by_cases l : x<2*a
    · exact f.rowB s p (fun z=>g ((stampIff.mp f.stamp .z).mp z))
        (fun z=>f.stamp.has .x (o ((stampIff.mp f.stamp .o).mp z))) l w
    have e := ends f
    by_cases b : x<3*a-3
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
      have ne := (f.fullC _ (by omega) b).mp w.1
      by_cases r : j<c-2
      · by_cases d : j%2=0 ∨ P (3*a+(j-1))
        · exact f.shallow s r d w
        by_cases h : j=1
        · subst j;exact c1 f (fun p=>d (.inr (by simpa using p))) w
        exact False.elim (d (.inr (f.lowD _ (by omega) (by omega))))
      obtain ⟨_,q⟩ := f.cReply s (by omega : c-2≤j) (by omega) (by omega)
      exact refute q.2 w
    by_cases j : x<3*a+1
    · rcases (show x=3*a-3 ∨ x=3*a-2 ∨ x=3*a-1 ∨ x=3*a by omega) with rfl|rfl|rfl|rfl
      · exact e.z w
      · exact e.y w
      · exact e.x w
      exact e.o w
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases l : d<c-2
    · exact refute (f.pairB (t:=c) s p (by omega) (by omega) s.even (by omega) l).2 w
    by_cases h : d=c-2
    · subst d;exact e.p w
    have := f.noD s w.1 (by omega) (by omega)
    by_cases q : 3*a+d=4*a-5
    · rw [q] at w;exact last f (by have := f.hi;omega) w
    obtain ⟨_,m⟩ := f.dReply s (by omega : c-1≤d) (by omega) (by omega)
    exact refute m.2 w

#print axioms solve

end
end NearPass.Index
