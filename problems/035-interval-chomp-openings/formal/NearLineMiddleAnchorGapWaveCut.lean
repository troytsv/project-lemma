import NearLineMiddleAnchorGapWave
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem keepStart (d : pairs P l r) (u : r%2=l%2)
    (h : ∀ i,l≤i → i<r → (Q i ↔ P i ∧ i<x)) (e : pop Q l r%2=0) :
    pairs Q l r := by
  intro i b t v
  rw [h _ b t,h _ (by omega) (by omega),d _ b t v]
  by_cases k : i+1=x
  · subst x
    have a := (d.sub (j:=i) (Nat.le_refl _) (Nat.le_of_lt t) rfl).even v
    rw [Gap.add _ (j:=i+1) (by omega) (by omega),
      pop0 (l:=i+1) (by intro z v u p;have := ((h z (by omega) u).mp p).2;omega),
      pop,ite_eq_left b,popEq (P:=Q) (Q:=P) (fun z j w=>(h _ j (by omega)).trans
        (and_iff_left (by omega)))] at e
    by_cases p : P (i+1)
    · rw [bit1 ((h _ b t).mpr ⟨(d _ b t v).mpr p,by omega⟩)] at e;omega
    exact iff_of_false (fun q=>p q.1) (fun q=>p q.1)
  exact and_congr_right (fun _=>by omega)

theorem keepEnd (d : pairs P l r) (u : r%2=l%2)
    (h : ∀ i,l≤i → i<r → (Q i ↔ P i ∧ x≤i)) (e : pop Q l r%2=0) :
    pairs Q l r := by
  intro i b t v
  rw [h _ b t,h _ (by omega) (by omega),d _ b t v]
  by_cases k : i+1=x
  · subst x
    have a := (d.sub (i:=i+2) (by omega) (Nat.le_refl _) (by omega)).even (by omega)
    rw [Gap.add _ (j:=i+2) (by omega) (by omega),
      popEq (P:=Q) (Q:=P) (l:=i+2) (fun z j w=>(h _ (by omega) w).trans (and_iff_left (by omega))),
      pop,ite_eq_left (show l≤i+1 by omega),
      pop0 (r:=i+1) (by intro z v u p;have := ((h z v (by omega)).mp p).2;omega)] at e
    by_cases p : P (i+1)
    · rw [bit1 ((h _ (by omega) (by omega)).mpr ⟨p,by omega⟩)] at e;omega
    exact iff_of_false (fun q=>p q.1) (fun q=>p q.1)
  exact and_congr_right (fun _=>by omega)

theorem Wave.hit (s : Size a c) (f : Wave a c r P) (pos : 0<i) (up : i<a)
    (e : F a c (cut a c P (a+i))%2=0) :
    pairs (cut a c P (a+i)) (2*a+k a c+1) (3*a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.odd
  unfold F at e
  rw [Gap.add _ (j:=2*a+k a c+1) (by omega) (by omega),
    pop0 (r:=2*a+k a c+1) (fun z l v p=>f.zero (by rw [show 2*a+k a c=z by omega];exact p.1)), Nat.zero_add] at e
  by_cases d : i≤k a c
  · exact keepEnd (x:=2*a+k a c+i) f.far (by omega)
      (by intro z b t;unfold cut;apply and_congr_right;intro _;unfold D;omega) e
  exact keepStart (x:=2*a+i) f.far (by omega)
    (by intro z b t;unfold cut;apply and_congr_right;intro _;unfold D;omega) e
end
end NearPass.Anchor.Gap
