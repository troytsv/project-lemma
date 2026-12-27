import EightJetEndPin
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}

theorem Base.belt (b:Base a P f) (tab:Complete) (l:a+11≤x) (h:x≤2*a-4) (p:P x) :
    together a P (pos a 17) x := by
  have lo:=b.lo
  by_cases e:x<2*a-7
  · exact b.high tab (by cases f <;>decide:buckle f 17 39) (by simp [Pick];omega) p
  let j:=x-(2*a-34)
  have y:27≤j ∧ j≤30:=by unfold j;omega
  have r:buckle f 17 j:=by simp [buckle];omega
  apply b.high tab r _ p
  unfold Pick pos
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  unfold j;omega

theorem Base.inner (b:Base a P f) (tab:Complete) (l:14≤i) (h:i≤18) :
    stop a P (pos a i) := by
  have lo:=b.lo
  have p:P (a+11):=b.active (by omega) (by omega)
  by_cases r:i=17
  · subst i
    exact (b.belt tab (by omega) (by omega) p).1
  by_cases u:i=15
  · subst i
    cases f
    · exact (b.high tab (by decide:buckle false 15 39) (by simp [Pick];omega) p).1
    have q:P (2*a-2):=by rw [b.body _ (by omega)];unfold initial hole;simp;omega
    exact (b.high tab (by decide:buckle true 15 32) (by simp [Pick,pos];omega) q).1
  exact (b.low tab (by simp [arc];omega:arc 6 i)).2

theorem Base.smallJ (b:Base a P f) (tab:Complete) (h:i<11) : stop a P i := by
  by_cases t:i<5
  · have q:=warmStop b (i:=i) (.inl t)
    rwa [pos,ite_eq_left h] at q
  obtain ⟨j,r⟩:∃ j,arc i j:=by
    rcases (show i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with v|v|v|v|v|v
    · subst i;exact ⟨32,by decide⟩
    · subst i;exact ⟨14,by decide⟩
    · subst i;exact ⟨19,by decide⟩
    · subst i;exact ⟨16,by decide⟩
    · subst i;exact ⟨19,by decide⟩
    subst i;exact ⟨18,by decide⟩
  exact (b.low tab r).1

end
end Interval.Eight.Jet.End
