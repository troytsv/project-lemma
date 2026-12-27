import DuoPassCalm
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

namespace Calm

theorem coast (h : Calm a c k n r P) (s : Bounds a c k n)
    (guard : Shell.Guard a c k n) (tx : t<x) (u : x≤n+1) (tl : 2≤t)
    (sep : t=2 ∨ r<t) (yp : P (4*a+k+t))
    (base : ∀ z, 4*a+k+2≤z → z<4*a+k+t → ¬P z)
    (ty : t<y) (v : y≤n+1) (ne : x≠y)
    (last : ∀ z,4*a+k+t<z → z<4*a+k+x → z<4*a+k+y → ¬P z)
    (fix : x=n → y≠n+1 → y≠n-1)
    (fix' : y=n → x≠n+1 → x≠n-1) :
    ¬goodAt a c off P (3*a+(k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.xu;have :=h.xl
  let R:=duo a c P (3*a+(k+x)) (3*a+(k+y))
  have l:=h.q (3*a+(k+x)) (by omega) (by omega)
  have q:=h.q (3*a+(k+y)) (by omega) (by omega)
  have full (z) (b : 3*a≤z) (t : z≤4*a) (v : z≠3*a+(k+x)) (w : z≠3*a+(k+y)) : R z :=
    ⟨⟨h.q z b t,by unfold D;omega⟩,by unfold D;omega⟩
  have upper (z) (l : 4*a<z) (u : z≤4*a+k+t) : R z ↔ P z :=
    ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  rintro ⟨_,w⟩
  apply (recursion.mp w).2
  refine ⟨_,⟨q,by unfold D;omega⟩,Shell.loss (P:=R) (r:=r) (t:=t) s guard
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
     fun z b=>full _ (by omega) (by omega) (by omega) (by omega),
     two (by omega) (by omega) (by omega) (by omega) l q (by omega) h.opening c,
     ?_,h.xl,h.xu,h.even,(upper _ (by omega) (by omega)).mpr h.xp,
     fun _ l u p=>h.minX _ l u p.1.1,tl,by omega,sep,(upper _ (by omega) (by omega)).mpr yp,?_⟩ ?_⟩
  · intro z p;have :=h.cap _ p.1.1;have b:=p.1.2;have d:=p.2;unfold D at b d
    by_cases lo : z≤4*a+n
    · omega
    by_cases l : z<4*a+k+2
    · exact False.elim (h.mid z (by omega) l p.1.1)
    by_cases g : z<4*a+k+t
    · exact False.elim (base z (by omega) g p.1.1)
    by_cases e : z=4*a+k+t
    · exact .inr (.inr e)
    exact False.elim (last z (by omega) (by omega) (by omega) p.1.1)
  · rw [popEq (Q:=P) (by intro z l u;exact upper z (by omega) (by omega))]
    exact h.left
  intro _ p v
  have b:=p.1.2;have d:=p.2;unfold D at b d
  have m : x=n ∨ y=n := by
    apply Classical.byContradiction;intro g;exact v (full _ (by omega) (by omega) (by omega) (by omega))
  exact full _ (by omega) (by omega) (by omega) (by omega)

theorem mouth (h : Calm a c k n r P) (s : Bounds a c k n)
    (guard : Shell.Guard a c k n) (tx : t<x) (u : x≤n+1) (tl : 2≤t)
    (sep : t=2 ∨ r<t) (yp : P (4*a+k+t))
    (base : ∀ z, 4*a+k+2≤z → z<4*a+k+t → ¬P z)
    (odd : pop P (4*a+k+3) (4*a+k+x)%2=1) :
    ¬goodAt a c off P (3*a+(k+x)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.xu;have :=h.xl;have :=h.even;have :=s.e
  by_cases endX : t=n
  · subst t
    have eq : x=n+1:=by omega
    subst x
    exact h.finish s (by omega) yp base
  by_cases short : x=t+1
  · exact h.coast s guard tx u tl sep yp base (by omega : t<n+1) (by omega) (by omega)
      (by intros;omega) (by intros;omega) (by intros;omega)
  by_cases bad : x=n ∧ t=n-2
  · refine h.coast s guard tx u tl sep yp base (by omega : t<n+1) (by omega) (by omega)
      ?_ (by intros;omega) (by intros;omega)
    intro z l u v p
    have : pop P (4*a+k+3) (4*a+k+x)=2:=by
      rw [Gap.add _ (by omega : 4*a+k+3≤4*a+k+t) (by omega),
        pop0 (by intro i l u;exact base i (by omega) u),
        show 4*a+k+x=z+1 by omega,grow _ (by omega),bit1 p,
        show z=4*a+k+t+1 by omega,grow _ (by omega),bit1 yp,pop0 (by intros;omega)]
    omega
  exact h.coast s guard tx u tl sep yp base (by omega : t<t+1) (by omega) (by omega)
      (by intros;omega) (by intros;omega) (by intros;omega)

#print axioms mouth
end Calm

end Shore
end
end Screen.Coast.Narrow
