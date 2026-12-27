module

public import Lemma034.GardenEven

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
def Mild (S A : Pool) (N : Nat) :=
  num N A%2=1 ∧ ∀ p, support S A p → num N (remove S A p)%2=0

def Rich (S A : Pool) (N : Nat) :=
  num N A%2=1 ∧
  (∀ p, support S A p → num N (remove S A p)%2=1 → Mild S (remove S A p) N) ∧
  ∀ r, r<2 → ∃ q, support S A q ∧ Mild S (remove S A q) N ∧
    num N (support S (remove S A q))%2=r

def EqualKind (S A B : Pool) (N : Nat) :=
  Mild S A N ∧ Mild S B N ∨ Rich S A N ∧ Rich S B N

theorem EqualKind.swap (h : EqualKind S A B N) : EqualKind S B A N :=
  h.imp And.symm And.symm

theorem EqualKind.first (h : EqualKind S A B N) : num N A%2=1 := by
  rcases h with p|p <;> exact p.1.1

def sameBit (S U A B : Pool) (N : Nat) :=
  num N (low S U)%2=(num N (support S A)+num N (support S B))%2

theorem sameBit.swap (h : sameBit S U A B N) : sameBit S U B A N := by
  unfold sameBit at *
  omega

def leftOver (S U A B : Pool) (x : Nat) :=
  low S U x ∧ ¬underTop S A x ∧ ¬underTop S B x

def Tied (S U : Pool) (N : Nat) :=
  ∃ A B, Split S U A B N ∧ sameBit S U A B N ∧ EqualKind S A B N

def back (S U : Pool) (N : Nat) :=
  ∃ y, safe U y ∧ Tied S (remove S U y) N

theorem add2 (d : apart A B) (e : ∀ i, C i ↔ A i ∨ B i) (N : Nat) :
    num N A + num N B = num N C := by
  have h : num N (fun i => C i ∧ A i) = num N A :=
    counted fun i _ => ⟨And.right,fun t => ⟨(e i).mpr (.inl t),t⟩⟩
  have k : num N (fun i => C i ∧ ¬A i) = num N B :=
    counted fun i _ => ⟨fun t => ((e i).mp t.1).resolve_left t.2,
      fun t => ⟨(e i).mpr (.inr t),fun a => d _ a t⟩⟩
  rw [←h,←k]
  exact splitNum N C A

theorem mild_one (q : ∀ j, A j → j<N) (a : onOne A) : Mild S A N := by
  obtain ⟨i,r,u⟩ := a
  have t := single (q i r) r (fun j _ => u j)
  refine ⟨by omega,?_⟩
  rintro p ⟨_,j,h,z⟩
  have e : num N (remove S A p)=0 :=
    zcount _ fun k w => w.2 (((u j h).trans (u k w.1).symm) ▸ z)
  omega

theorem Split.count (v : Split S U A B N) :
    num N (support S A)+num N (support S B)+num N (leftOver S U A B)=
      num N (low S U) := by
  rw [add2 v.bare (C:=un (support S A) (support S B)) (fun _ => Iff.rfl)]
  apply add2
  · intro i w e
    exact w.elim (fun f => e.2.1 f.2) (fun f => e.2.2 f.2)
  intro i
  constructor
  · intro r
    by_cases w : underTop S A i
    · exact .inl (.inl ⟨r.1,w⟩)
    by_cases c : underTop S B i
    · exact .inl (.inr ⟨r.1,c⟩)
    exact .inr ⟨r,w,c⟩
  exact fun w => w.elim (fun t => t.elim (visible v.d v.lo) (visible v.d v.ro)) And.left

theorem Split.idle (v : Split S U A B N) (g : Numerical S m)
    (a : leftOver S U A B x) : Split S (remove S U x) A B N := by
  have q := v.cut g x
  rwa [nocut a.2.1,nocut a.2.2] at q

theorem Split.duet (v : Split S U A B N) (g : Numerical S m)
    (h : sameBit S U A B N) (k : EqualKind S A B N)
    (s : leftOver S U A B x) : back S (remove S U x) N := by
  have a := v.count
  unfold sameBit at h
  obtain ⟨y,t,e⟩ := others (v.d.bd s.1.2) s (by omega)
  have u := v.idle g s
  have r : leftOver S (remove S U x) A B y :=
    ⟨(low_cut g s.1.1.1 _ _).mpr ⟨t.1,e⟩,t.2⟩
  have := v.d.lost g s.1
  have := u.d.lost g r.1
  exact ⟨y,⟨r.1.2,r.1.1.1.2⟩,A,B,u.idle g r,by unfold sameBit; omega,k⟩

end Chomp.Garden
