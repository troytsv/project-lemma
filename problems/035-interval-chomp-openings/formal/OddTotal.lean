import LongTips
import BothOdd
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x y : Nat}
theorem returnTo (first : opening a c x) (u : x<y) (h : Hit a c x y) :
    Answer a c y x := by
  have eq : remaining a c (remaining a c (S a c) y) x=remaining a c (S a c) x := by
    funext z;apply propext
    change ((S a c z ∧ ¬Hit a c y z) ∧ ¬Hit a c x z) ↔ _
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,fun q => p.2 (h.trans q)⟩,p.2⟩⟩
  exact ⟨Nat.pos_of_ne_zero first.2.1,⟨first.1,fun g => Nat.not_le_of_gt u (Hit.far g)⟩,
    eq.symm ▸ first.2.2⟩

theorem absorb (first : opening a c x) (u : x<y) (h : Hit a c x y) :
    ¬opening a c y := (returnTo first u h).reject

theorem endpoints (hc : 0<c) (lt : c<a) (l : opening a c a)
    (r : opening a c (a+(a-c))) (w : opening a c x) : a≤x ∧ x+c≤2*a := by
  have nz := w.2.1
  obtain ⟨n,j,rfl,d⟩ := repr w.1
  cases n with
  | zero => simp at d;omega
  | succ n =>
    rw [Nat.succ_mul] at d ⊢
    by_cases e : 1≤n
    · have b := Nat.mul_le_mul_right a e
      have g := Nat.mul_le_mul_right (a-c) e
      rw [Nat.one_mul] at b g
      by_cases p : j≤n*(a-c)
      · exact False.elim (absorb l (by rw [Nat.succ_mul];omega)
          ⟨_,rowS lt _ _ p,by rw [Nat.succ_mul];omega⟩ w)
      exact False.elim (absorb r (by rw [Nat.succ_mul];omega)
        ⟨_,rowS lt n (j-(a-c)) (by omega),by rw [Nat.succ_mul];omega⟩ w)
    rw [show n=0 by omega,Nat.zero_mul] at d ⊢
    omega

theorem setupOdd (hc : 0<c) (lt : c<a) (a1 : a%2=1) (c1 : c%2=1)
    (thin : a+1<2*c) (p : i%2=1) (v : i+c≤a) :
    Narrow a c i (a-c) (a-c-i) (a/(a-c)) (a%(a-c)) := by
  let k := a-c
  have ek : k%2=0 := by unfold k;omega
  have pk : 0<k := by unfold k;omega
  have id : a=a/k*k+a%k := by
    rw [Nat.mul_comm,Nat.add_comm];exact (Nat.mod_add_div _ _).symm
  have rm := Nat.mod_lt a pk
  have m : a/k*k%2=0 := by rw [Nat.mul_mod,ek,Nat.mul_zero]
  have q : 2≤a/k := by
    apply Nat.le_of_not_gt;intro n
    have z := Nat.mul_le_mul_right k (show a/k≤1 by omega)
    rw [Nat.one_mul] at z
    unfold k at *;omega
  constructor
  · exact ⟨hc,lt,by omega,by omega,id,by unfold k at *; omega,Nat.le_trans (by decide) q,
      by omega,by unfold k at *;omega⟩
  · exact q
  · exact p
  · omega
  unfold k at *;omega

theorem entire (hc : 0<c) (lt : c<a) (oa : a%2=1) (oc : c%2=1) (x : Nat) :
    opening a c x ↔ a≤x ∧ x+c≤2*a ∧ x%2=1 := by
  by_cases b : 2*c≤a+1
  · exact bothOdd ⟨hc,lt,b⟩ oa oc x
  have win (g : Nat) (p : a≤g) (q : g+c≤2*a) (r : g%2=1) : opening a c g :=
    (Physical.equiv lt).mpr (CheckBlind.progress hc lt oa oc g p q r)
  constructor
  · intro w
    obtain ⟨d,e⟩ := endpoints hc lt (win a (by omega) (by omega) oa)
      (win _ (by omega) (by omega) (by omega)) w
    refine ⟨d,e,?_⟩
    apply Classical.byContradiction; intro z
    have f := (setupOdd (i:=x-a) hc lt oa oc (by omega) (by omega) (by omega)).bar
    rw [show a+(x-a)=x by omega] at f
    exact f w
  exact fun h => win x h.1 h.2.1 h.2.2

#print axioms entire

end
end Twins
