import NearLineMiddleAnchorReserveWin
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

def Cut (a t h x : Nat) :=
  (h=t ∧ x=3*a+(t-1)) ∨ (h<t ∧ h%2=1 ∧ x=a+h)

theorem Court.panel (s : Size a c) (f : Court a c q P)
    (l : 1≤h) (v : t<c-2) (e : t%2=0) (g : Cut a t h x) :
    Panel a c h (duo a c P (a+t) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold Cut at g
  let Q := duo a c P (a+t) x
  have b : ∀ j,j<c-2 → (Q (a+j) ↔ j≠h ∧ j≠t) := by
    intro j d;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.left s _ (by omega))];omega
  have m : ∀ j,j≤h → U a Q j=j := by
    intro j d;unfold U
    rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact (b i (by omega)).mpr (by omega))]
    omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),l,by omega,
    (f.stock s).same (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    fun _ _=>(b _ (by omega)).mpr (by omega),fun _ p=>((b _ (by omega)).mp p).1 rfl,?_,?_,?_⟩
  · intro j u r
    change U a Q j%2=h%2
    have dis : j=h ∨ j=t ∨ j=c-3 :=
      r.elim (fun _=>by omega) (fun n=>by apply Classical.byContradiction;intro _;exact n ((b j (by omega)).mpr (by omega)))
    by_cases d : j=h
    · subst j;rw [m _ (by omega)]
    have edge : U a Q (h+1)=h := by
      rw [stepN (show ¬Q (a+h) from fun p=>((b _ (by omega)).mp p).1 rfl),m _ (by omega)]
    have aux : ∀ i,h<i → i≤t → U a Q i=i-1 := by
      intro i x y;unfold U at *
      rw [Gap.add _ (j:=a+(h+1)) (by omega) (by omega),
        popfull (l:=a+(h+1)) (by
          intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
          exact (b _ (by omega)).mpr (by omega))]
      omega
    by_cases d : j=t
    · subst j;rw [aux _ (by omega) (by omega)];omega
    have k' : U a Q (t+1)%2=h%2 := by
      rw [stepN (show ¬Q (a+t) from fun p=>((b _ (by omega)).mp p).2 rfl)]
      by_cases w : h=t
      · rw [m _ (by omega),w]
      rw [aux _ (by omega) (by omega)];omega
    unfold U at *
    rw [Gap.add _ (j:=a+(t+1)) (by omega) (by omega),
      popfull (l:=a+(t+1)) (by
        intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
        exact (b _ (by omega)).mpr (by omega))]
    omega
  · intro z d u;rw [duoEq,f.zone _ d u];unfold D;omega
  intro z p;have := p.1.2;have w:=p.2;unfold D at this w;omega
end
end NearPass.Anchor.Reserve
