import ILowHole
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Notch.prefix (_g : Zone a c r d m s) (b : Notch a c r d s t P) (u : i≤s)
    : bs a P 0 i + (if t<i then 1 else 0)=i := by
  unfold bs; split
  · have v := popDrop (l:=0) (r:=i) (x:=t) (P:=allPts) (Q:=T a P) (by omega)
      (by omega) trivial (by
        intro j _ w; rw [b.block j (by omega),and_iff_right (show allPts j from trivial)])
    rw [popfull (P:=allPts) (by intros; trivial)] at v; omega
  rw [popfull (fun z _ v=>(b.block z (by omega)).mpr (by omega))]; omega

theorem Notch.checkpoint (g : Zone a c r d m s) (b : Notch a c r d s t P) (h : i<d)
    (w : bs a P 0 i%2=0) : (i≤s ∨ T a P s) ∧
    ((i≤t ∧ i%2=0) ∨ (t<i ∧ i%2=1)) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have k := b.short
  by_cases u : i≤s
  · have p := b.prefix g u; split at p <;> omega
  have v := b.prefix g (Nat.le_refl s)
  unfold bs at v w; rw [show i=s+1 by omega,pop,ite_eq_left (by omega)] at w
  rw [ite_eq_left k] at v
  rcases digit (T a P) s with ⟨_,p⟩|⟨_,_⟩
  · exact ⟨.inr p,.inr ⟨by omega,by omega⟩⟩
  omega

theorem Notch.cCount (g : Zone a c r d m s) (b : Notch a c r d s t P)
    (l : m≤i) (h : i<d) (w : bs a P 0 i%2=0) :
    cs a P (i-m) i=min i t-(i-m) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have q := b.checkpoint g h w
  have u := b.short; have y := b.enough; have := b.odd
  unfold cs
  rw [Gap.add _ (j:=min i t) (by omega) (by omega),popfull ?_,
    pop0 (by intro j z v p; have := b.roof (2*a+j) (by omega) p; omega),Nat.add_zero]
  intro j v k
  apply b.lock _ (by omega) (by omega)
  by_cases e : T a P s
  · exact .inr (.inl e)
  have := q.1.resolve_right e
  exact (by omega)

theorem Notch.quiet (g : Zone a c r d m s) (b : Notch a c r d s t P) :
    ¬underA a c P := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step; have := g.band
  have := b.enough; have := b.short; have := b.odd
  rintro ⟨i,h,w⟩
  obtain ⟨l,u,v,z⟩ := (b.plain g (fun j y=>(b.block _ (by omega)).mpr (by omega)) h).mp w
  rw [b.cCount g l u v] at z
  have := (b.checkpoint g u v).2; omega
end
end Isle
