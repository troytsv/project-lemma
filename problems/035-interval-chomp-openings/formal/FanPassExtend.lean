import FanPassExtendA
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem popPair {l b : Nat} (p : P x) (q : cut a c P x y) (u : l≤x) (v : x<b)
    (r : l≤y) (t : y<b) (w : b≤x+a) (k : b≤y+a) :
    pop (duo a c P x y) l b + 2 = pop P l b := by
  have := dPop (c:=c) w u v p
  have := dPop (c:=c) k r t q
  unfold duo;omega

theorem missLate (m : miss a c i P) (u : a≤x) : miss a c i (cut a c P x) :=
  fun j l => ⟨fun h => (m _ l).mp h.1,fun n => survives ((m _ l).mpr n) (by omega) (by omega)⟩

theorem extended (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (j : 1≤i) (k : i≤c-2) (m : miss a c i P) (r : rows a c i P)
    (p : P a) (d : ¬P (2*a)) (l : low a i P%2=1)
    (e : top a i P%2=0) (f : far a c i P%2=0) : Lose a c P := by
  have := s.width; have := s.offset
  apply rule (I:=fun Q => Q (a-1) ∧ miss a c i Q ∧ rows a c i Q ∧ Q a ∧ ¬Q (2*a) ∧
    low a i Q%2=1 ∧ top a i Q%2=0 ∧ far a c i Q%2=0)
    g (by intro z q;have := r _ q;omega) ⟨t,m,r,p,d,l,e,f⟩
  rintro Q u ⟨t,m,r,p,d,l,e,f⟩ ih
  refine ⟨safeB s u p,?_⟩
  intro x q
  have w := r _ q
  have h := u.1 _ q;unfold second hole at h
  by_cases et : x=a-1
  · subst x;exact noT s u (by omega) r (by omega) (by omega)
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases ea : x<a
  · exact extendedA s u t j k m r p d l f q (by omega) (by omega)
  by_cases eb : x<a+i
  · exact takeT s (step u _) tt (by omega) (fun _ v => r _ v.1)
      (grMiss s (by omega) (missLate m (by omega)))
      (by unfold low at *;have := dPop (a:=a) (c:=c) (l:=a) (r:=a+i)
            (by omega) (by omega) eb q;omega)
      (by unfold far; rw [cPop (by omega) (by omega)];exact f)
  have hit (y) (v : Q y) (lo : 2*a+1-c+i≤y) (hi : y<2*a+i) (ne : y≠x)
      (hc : top a i (duo a c Q x y)%2=0) (hf : far a c i (duo a c Q x y)%2=0) :
      Win a c (cut a c Q x) := by
    have z := survives (a:=a) (c:=c) (x:=x) v ne (by omega)
    refine Play.pick z (ih x q y z ⟨survives tt (by omega) (by omega),
      missLate (missLate m (by omega)) (by omega),fun _ b => r _ b.1.1,
      survives (survives p (by omega) (by omega)) (by omega) (by omega),
      fun b => d b.1.1,?_,hc,hf⟩)
    unfold duo low;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)];exact l
  by_cases ec : x<2*a
  · obtain ⟨y,b1,b2,v,ne⟩ := popOther (l:=2*a+1-c+i) (r:=2*a-1) (by omega) (by omega) q f
    refine hit y v b1 (by omega) ne ?_ ?_
    · unfold duo top;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)];exact e
    have := popPair (a:=a) (c:=c) q (survives v ne (by omega)) (by omega) (by omega)
      b1 b2 (by omega) (by omega)
    unfold far at *;omega
  obtain ⟨y,b1,b2,v,ne⟩ := popOther (l:=2*a) (r:=2*a+i) (by omega) (by omega) q e
  refine hit y v (by omega) b2 ne ?_ ?_
  · have := popPair (a:=a) (c:=c) q (survives v ne (by omega)) (by omega) (by omega)
      b1 b2 (by omega) (by omega)
    unfold top at *;omega
  unfold duo far;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)];exact f
#print axioms extended
end
end Rim.Fans
