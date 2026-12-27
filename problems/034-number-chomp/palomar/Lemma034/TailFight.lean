module

public import Lemma034.TailDuo

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W : Pool} {m N x y p q i j k z t h : Nat}

def ShortReplies (S : Pool) (N : Nat) :=
  ∀ x, safe S x → x<N →
    ∃ y, safe (apery S x) y ∧ Losing S (Cut S S x y) ∧
      (Clears S N x ∨ Clears S N y) ∧ y<N

theorem agrees (u : Untouched S U N) (a : Clears S N x ∨ Clears S N y) :
    Cut S U x y = Cut S S x y := by
  funext i
  apply propext
  constructor
  · exact fun p => ⟨⟨u.1 _ p.1.1,p.1.2⟩,p.2⟩
  intro p
  have l : i<N := Nat.lt_of_not_ge fun w =>
    a.elim (fun t => p.1.2 (t i w)) (fun t => p.2 (t i w))
  exact ⟨⟨u.2.1 _ l p.1.1,p.1.2⟩,p.2⟩

theorem mate (r : Rail S m N) (u : Untouched S U N)
    (w : N≤x) (t : safe U x) :
    ∃ y, safe (remove S U x) y ∧ Untouched S (Cut S U x y) N := by
  have l := r.limit
  have h := r.wide
  have n := r.even
  by_cases e : x%2=0
  · refine ⟨x+1,⟨⟨(u.2.2 x w e).mp t.1,?_⟩,by omega⟩,u.pair r.sides w e⟩
    rintro ⟨i,v,b⟩
    have := r.g.least ⟨v,by omega⟩
    omega
  have b : N≤x-1 := by omega
  have a : (x-1)%2=0 := by omega
  have d : x-1+1=x := by omega
  refine ⟨x-1,⟨⟨(u.2.2 _ b a).mpr (by rw [d];exact t.1),?_⟩,by omega⟩,?_⟩
  · rintro ⟨_,_,_⟩;omega
  have c := u.pair r.sides b a
  rw [Cut,d,exchange_moves] at c
  exact c

theorem local_reply (s : ShortReplies S N) (u : Untouched S U N)
    (t : safe U x) (l : x<N) :
    ∃ y, safe (remove S U x) y ∧ Losing S (Cut S U x y) := by
  obtain ⟨y,h,w,e,k⟩ := s x ⟨u.1 _ t.1,t.2⟩ l
  exact ⟨y,⟨⟨u.2.1 _ k h.1.1,h.1.2⟩,h.2⟩,by rwa [agrees u e]⟩

theorem entire (r : Rail S m N) (s : ShortReplies S N) : Losing S S := by
  have small {U : Pool} {k : Nat} (u : Untouched S U N) (d : Down S U k) : Losing S U := by
    generalize eq : num k U=t
    induction t using Nat.strongRecOn generalizing U with
    | ind t ih =>
      apply Losing.make
      intro i a
      by_cases l : i<N
      · exact local_reply s u a l
      obtain ⟨j,b,v⟩ := mate r u (by omega) a
      have q := d.cut r.g i
      exact ⟨j,b,ih _ (Nat.lt_of_lt_of_eq (Nat.lt_trans (q.size r.g b) (d.size r.g a)) eq)
        v (q.cut r.g j) rfl⟩
  have u : Untouched S S N := by
    refine ⟨fun _ => id,fun _ _ => id,?_⟩
    intro i l _
    exact iff_of_true (positive r.g r.g.basic (r.early i l)).1
      (positive r.g r.g.basic (r.early (i+1) (by omega))).1
  apply Losing.make
  intro i a
  by_cases l : i<N
  · exact local_reply s u a l
  obtain ⟨j,b,v⟩ := mate r u (by omega) a
  have z : Tail S N := fun y e => (positive r.g r.g.basic (r.early y (by omega))).1
  exact ⟨j,b,small v ((opening_board r.g z i).cut r.g j)⟩

theorem no_start (r : Rail S m N) (s : ShortReplies S N) :
    ¬∃ x, starts S x := by
  have z : Tail S N := fun y e => (positive r.g r.g.basic (r.early y (by omega))).1
  rintro ⟨x,b⟩
  obtain ⟨a,w⟩ := (Actual.opening r.g z _).mp b
  exact losing_excludes (entire r s) x a w

end Chomp.Fence
