import HOddPath
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def lowZone (a d m i x : Nat) := ring d m x ∨ i=1 ∧ x=a-1

theorem oddClear (g : FieldG a c r d m s) (h : i<m) :
    Clearing a c (clue a m) (OddPath a c d m i)
      (lowZone a d m i) (tipZone a m i) (2*a+i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_,fun _ f=>f.quiet g,?_,?_,?_⟩
  · intro x v; unfold lowZone ring tipZone at v; omega
  · intro x y v w; unfold lowZone ring tipZone at v; unfold D at w; omega
  · intro x y v w; unfold tipZone at v; unfold lowZone ring at w; unfold D; omega
  · intro Q f x w
    have n := (recursion.mp w.2).1
    rcases f.toDome.places w.1 with v|v|v|⟨l,u⟩|v
    · exact False.elim (n (f.xTrap g v w.1))
    · exact .inl (.inl v)
    · by_cases k : i=1
      · exact .inl (.inr ⟨k,v⟩)
      subst x; have := f.odd; exact False.elim (n (f.pinTrap g (by omega)))
    · exact False.elim (n (f.wTrap g l u w.1))
    exact .inr v
  · intro Q f x v _
    unfold lowZone ring tipZone at v
    refine ⟨f.toDome.stay g (by omega) (by omega),f.odd,?_,?_⟩
    · intro j; exact ⟨f.pin j,by unfold D; omega⟩
    intro j l; rw [before (by omega),f.single j l]
  intro Q f y l p
  have v : ring d m (2*m) := ⟨by omega,by omega⟩
  exact ⟨2*m,.inl v,f.toDome.forceR g p (by have := l.1; omega) v,
    fun _ t=>rowsForce g h v t⟩

theorem lowTally (g : FieldG a c r d m s) :
    tally (2*a+i) (lowZone a d m i) P=Rn d m P+(if i=1 then J a P else 0) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold tally
  rw [Gap.add _ (j:=a-1) (by omega) (by omega)]
  congr 1
  · apply Gap.intervalPop _ _ (by omega) (by omega)
    intro y l u
    rw [and_comm]; apply and_congr_right; intro _
    unfold lowZone ring; omega
  split
  next z =>
    rw [show J a P=pop P (a-1) (a-1+1) from (bitPop _ _).symm]
    apply Gap.intervalPop _ _ (by omega) (by omega)
    intro y l u; rw [and_comm]; apply and_congr_right; intro _
    unfold lowZone ring; omega
  next z =>
    apply pop0; intro y l h p
    have := p.1; unfold lowZone ring at this; omega

theorem oddX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (v : P a) (h : i<m) (o : i%2=1) :
    goodAt a c (clue a m) P i ↔
      (Rn d m P + if i=1 then 1 else 0)%2=0 ∧ spanT a m i P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p : OddPath a c d m i (cut a c P i) :=
    ⟨dome g f h (z:=0) (by omega) (iff_of_true v rfl),o,
      fun _=> ⟨f.pin,by unfold D; omega⟩,fun j l=>by
        rw [hkeep (by omega) (by omega),and_iff_right (f.full _ l)]⟩
  have e : J a (cut a c P i)=1 := bit1 ⟨f.pin,by unfold D; omega⟩
  have b : tally (2*a+i) (tipZone a m i) (cut a c P i)=spanT a m i P := by
    apply Gap.intervalPop P _ (by omega) (by omega)
    intro y l u; unfold tipZone cut D
    refine ⟨fun q=>⟨q.2.1,q.1⟩,fun q=>⟨q.2,q.1,by omega⟩⟩
  rw [goodAt,and_iff_right (f.full _ h),(oddClear g h).loss p (cutBound ..),
    lowTally g,Rkeep g (.inl h),e,b]

#print axioms oddX

end
end EvenH
