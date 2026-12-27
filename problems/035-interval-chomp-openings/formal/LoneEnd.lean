import LoneWide
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
theorem Lone.moveB (σ : Pass a c) (s : Lone a c r m w P) (v : i<a) (p : T a P i)
    (ih : ∀ y, cut a c P (a+i) y → Lone a c r m w (duo a c P (a+i) y) →
      Loss a c σ.J (duo a c P (a+i) y)) : failed a c σ.J P (a+i) := by
  by_cases h : i=0
  · subst i; exact σ.zero s.toDeck p
  have := s.away; have := s.length; have := s.small
  obtain ⟨t,y,b,e,f⟩ := s.pre
  rcases e with d|d
  · exact s.beyond σ v (by omega) p (fun x k g q => by have := (f x k g).mp q; omega) ih
  by_cases g : w≤t
  · exact s.beyond σ v (by omega) p (fun x k g q => by have := (f x k g).mp q; omega) ih
  have wt := (f t y (by omega)).mpr (Nat.le_refl t)
  by_cases z : t=i
  · subst t
    have e1 := s.att.1
    unfold left at e1
    rw [Gap.add _ (j:=i) (by omega) (by omega),
      popSingle (x:=0) (by omega) (by omega) s.firstB (fun j _ h q => by
        by_cases z : j=0
        · exact z
        have := (f j (by omega) (by omega)).mp q
        omega),
      popfull (fun j h k => (f j (by omega) k).mpr h)] at e1
    have t : i+1<w := by omega
    have q := (f (i+1) (by omega) t).mpr (by omega)
    have n : i+1<a := by omega
    have u := (topMove (c:=c) v n (P:=P)).mpr ⟨q,by omega⟩
    apply reply u
    refine ih _ u (s.two v n y (by omega) p q (by omega) (by omega) (by omega) ?_ ?_)
    · unfold inBand; split <;> split <;> omega
    refine ⟨i+2,by omega,by omega,.inr (by omega),fun j h k => ?_⟩
    rw [Tpair v n (by omega),f j h k]
    omega
  exact σ.oddReply s.toDeck (by have := s.rent; omega) v p (by omega) s.firstB y (by omega) d wt z
    (fun j h k q => by have := (f j h (by omega)).mp q; omega)

theorem lone (σ : Pass a c) (s : Lone a c r m w P) : Loss a c σ.J P := by
  refine σ.steps (F:=Lone a c r m w) s (fun _ q => σ.intact q.toParams q.floor) (n:=2*a+r) (fun _ q => q.bound) ?_
  intro Q z x p ih
  by_cases e : x<a
  · exact z.moveA σ e
  by_cases h : x<2*a
  · obtain ⟨i,rfl⟩ : ∃ i, x=a+i := ⟨x-a,by omega⟩
    exact z.moveB σ (by omega) p ih
  obtain ⟨i,rfl⟩ : ∃ i, x=2*a+i := ⟨x-2*a,by omega⟩
  exact z.moveC σ p

#print axioms lone
end
end Layers
