module

public import Lemma034.PanelGood

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

theorem upper_step (v : Panels S m N D R) (w : Good S m N x t R l H U)
    (a : High S U y) :
    ∃ p, safe (remove S U y) p ∧ Kept S m N x t R (Cut S U y p) := by
  have g := v.rail.g
  have q := w.data.valid
  have r := shallow g q v.cap
  have z := w.data.pop g r a
  have h := w.weight
  have l1 : num N (low S (remove S U y))%2=0 := by rw [lower_unchanged g q a];exact w.base
  have u1 : num N (High S (remove S U y))%2=1 := by
    have := upper_lost g q r a
    have := w.tops
    omega
  by_cases remaining : ∃ i, special S m (remove S U y) i
  · obtain ⟨p,d,b⟩ := v.stable z.valid (z.anchor g) l1 remaining
    have c := z.pop g (r.cut y) d.1
    refine ⟨p,d.1.1,.inr ⟨_,_,c,?_,(w.small.next y).next p,?_,?_,b⟩⟩
    all_goals unfold Cut
    · have := tick_limit S m N H y
      have := dec (m:=m) q y
      have := dec_one g z.valid (r.cut y) d
      rw [tick_same d]
      omega
    · rw [lower_unchanged g z.valid d.1]
      exact l1
    have := upper_lost g z.valid (r.cut y) d.1
    omega
  obtain ⟨p,_,d⟩ := Fan.nonempty (show num N (High S (remove S U y))≠0 by omega)
  refine ⟨p,d.1,.inl ?_⟩
  apply even_finish g (z.valid.cut g p) ((r.cut y).cut p)
  · rw [lower_unchanged g z.valid d]
    exact l1
  · have := upper_lost g z.valid (r.cut y) d
    omega
  exact fun i e => remaining ⟨i,e.was⟩

theorem joint (v : Panels S m N D R) (u : Robust S m N t D)
    (w : Good S m N x t R l H U) : Losing S U := by
  have g := v.rail.g
  generalize eq : num N U=k
  induction k using Nat.strongRecOn generalizing U H l with
  | ind k ih =>
    apply (w.data.valid.play g).mpr
    rintro ⟨y,a,h⟩
    by_cases e : y=m
    · subst y;exact w.test h
    have next : ∃ p, safe (remove S U y) p ∧ Kept S m N x t R (Cut S U y p) := by
      by_cases b : Atom S y
      · exact lower_step v u w ⟨b,a.1⟩ e
      exact upper_step v w ⟨a,b⟩
    obtain ⟨p,c,d⟩ := next
    apply losing_excludes h _ c
    rcases d with win|⟨l',H',w'⟩
    · exact win
    have q := w.data.valid
    exact ih _ (Nat.lt_of_lt_of_eq (Nat.lt_trans ((q.cut g _).size g c) (q.size g a)) eq)
      w' rfl

end Chomp.Fence
