import INotchC
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Notch.hitB (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (l : 1≤j) (h : j<s) (p : T a P j) :
    underA a c (cut a c P (a+j)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have u := b.short; have := b.enough; have := b.odd
  have ne := (b.block _ h).mp p
  have bc (i) (w : j<i) (v : i≤s) :
      bs a (cut a c P (a+j)) 0 i+1=bs a P 0 i :=
    popDrop (by omega) w p (fun _ _ _=>topMove (by omega) (by omega))
  have cc (i) (w : m<i) (v : i≤s) :
      cs a (cut a c P (a+j)) (i-m) i=min (min t j) i-(i-m) := by
    let z := max (i-m) (min (min t j) i)
    have bounds : i-m≤z ∧ z≤i := by unfold z; omega
    unfold cs
    rw [Gap.add _ (j:=z) (by omega) (by omega),popfull ?_,pop0 ?_]
    · unfold z; omega
    · intro y x r1 f; have := b.roof (2*a+y) (by omega) f.1
      have k := f.2; unfold D at k; unfold z at *; omega
    intro y x r1
    unfold z at *
    exact ⟨b.lock _ (by omega) (by omega) (by omega),by unfold D; omega⟩
  have v := b.prefix g (Nat.le_refl s)
  rw [ite_eq_left u] at v
  have q := cc s (by omega) (by omega)
  have y := bc s h (by omega)
  by_cases e : cs a (cut a c P (a+j)) (s-m) s%2=0
  · exact ⟨s,by omega,(Ready.late g.toShape (b.front.cutAt (by omega))
      (by omega) (by omega)).mpr ⟨by omega,e⟩⟩
  have o : s-m<j ∧ j<t ∧ j%2=0 := by omega
  have hj := bc (j+1) (by omega) (by omega)
  have cj := cc (j+1) (by omega) (by omega)
  have vj := b.prefix g (i:=j+1) (by omega)
  rw [ite_eq_right (by omega)] at vj
  exact ⟨j+1,by omega,(Ready.late g.toShape (b.front.cutAt (by omega))
      (by omega) (by omega)).mpr ⟨by omega,by omega⟩⟩
end
end Isle
