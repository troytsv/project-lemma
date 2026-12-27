import NearLineMiddlePassCourtLive
namespace NearPass.Wing
open Interval NearRim Band Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Court.plain (s : Size a c) (f : Court a c P) (h : Pattern a c P) : Loss a c off P := by
  have := s.width;have := s.offset
  apply f.win s
  · intro i l j e
    exact refute (y:=a+(i-1)) ⟨survives (f.left _ (by omega)) (by omega) (by omega),
      f.applyLive s h (r:=i-1) (by omega) (by omega) (.inl ⟨by omega,rfl,by omega⟩)⟩
  intro i l j
  exact refute (y:=2*a+(c-2)) ⟨survives (f.row s (by omega) (by omega)) (by omega) (by omega),
    f.applyLive s h l j (.inr ⟨rfl,rfl⟩)⟩

theorem makeCourt (s : Size a c) (f : Frame a c P) (j : c-1<i)
    (u : i<2*(c-1)) (r : ∀ z, a≤z → z<2*a+(c-1) → P z)
    (w : ∀ z, 3*a≤z → (duo a c P (a+i) (a+(c-1)) z ↔
      P z ∧ 3*a+(i-(c-1))≤z ∧ z<3*a+(c-2))) (t : P (3*a+(c-3)))
    (e : pop P (3*a+(i-(c-1))) (3*a+(c-2))%2=1) :
    Court a c (duo a c P (a+i) (a+(c-1))) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  let Q := duo a c P (a+i) (a+(c-1))
  have d : i-(c-1)<c-2 := by
    by_cases v : i-(c-1)<c-2
    · exact v
    rw [pop0 (by intro z j t;omega)] at e;omega
  have b : above a Q+2=above a P :=
    duoCount (a:=a) (r (a+i) (by omega) (by omega)) (r (a+(c-1)) (by omega) (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
  have v : above a P=2*a-a := popfull (fun _ j t=>r _ j (by omega))
  refine ⟨duoFrame f (by omega) (by omega),?_,?_,?_,show above a Q%2=1 by omega,?_,
    fun z l p=>(w _ l).mp p |>.2.2,
    (w _ (by omega)).mpr ⟨t,by omega,by omega⟩,?_⟩
  · exact fun _ _ => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (r _ (by omega) (by omega))
  · intro z l q
    unfold k at l
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (r _ (by omega) (by omega))
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (r _ (by omega) (by omega))
  · intro z l q
    rw [duoEq];unfold D
    exact ⟨by omega,fun h=> ⟨r _ (by omega) h,by omega⟩⟩
  rw [Gap.add _ (j:=3*a+(i-(c-1))) (by omega) (by omega),pop0 (l:=3*a) (by
    intro z l q p;have := (w z l).mp p;omega),Nat.zero_add,popEq (Q:=P) (by
      intro z l q;rw [w z (by omega)];exact and_iff_left ⟨l,q⟩)]
  exact e

theorem courtAttack (s : Size a c) (f : Frame a c P)
    (j : c-1≤i) (u : i<(c-2)+(c-1)) (o : i%2=0)
    (r : ∀ z, a≤z → z<2*a+(c-1) → P z) (g : ¬P (3*a+(c-2)))
    (t : P (3*a+(c-3))) (d : pairs P (3*a+1) (3*a+(c-3))) :
    goodAt a c off (cut a c P (a+i)) (a+(c-1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  let Q := duo a c P (a+i) (a+(c-1))
  have w : ∀ z, 3*a≤z → (Q z ↔ P z ∧ 3*a+(i-(c-1))≤z ∧ z<3*a+(c-2)) := by
    intro z l;unfold Q;rw [duoEq];apply and_congr_right;intro p
    have ne : z≠3*a+(c-2) := fun e=>g (e ▸ p)
    unfold D;omega
  have h : pairs P (3*a+(i-(c-1))) (3*a+(c-3)) := d.sub (by omega) (by omega) (by omega)
  have e := h.even (by omega)
  have cnt : pop P (3*a+(i-(c-1))) (3*a+(c-2))%2=1 := by
    rw [Gap.add _ (j:=3*a+(c-3)) (by omega) (by omega),
      popSingle (l:=3*a+(c-3)) (by omega) (by omega) t (by intros;omega)]
    omega
  refine ⟨survives (r _ (by omega) (by omega)) (by omega) (by omega),
    (makeCourt s f (by omega : c-1<i) (by omega) r w t cnt).plain s ⟨?_,?_⟩⟩
  · intro p;have := (w _ (by omega)).mp p;omega
  intro z l k m
  change Q z ↔ Q (z+1)
  rw [w _ (by omega),w _ (by omega),d z l k m]
  apply and_congr_right;intro _;omega

#print axioms courtAttack

end
end NearPass.Wing
