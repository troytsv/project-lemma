import NearLineMiddlePassDouble
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem shortTwo (b : i≤l) (d : l<r) (e : r<j)
    (h : ∀ z, i≤z → z<j → (P z ↔ z≠l ∧ z≠r)) : pop P i j+2=j-i := by
  rw [Gap.add _ (j:=r) (by omega) (by omega)]
  have := cutCount (P:=P) b (show l<r from d) (by intro z m k;rw [h _ m (by omega)];omega)
  have := cutCount (P:=P) (Nat.le_refl r) e (by intro z m k;rw [h _ (by omega) k];omega)
  omega

theorem Double.lowParity (s : Size a c) (f : Double a c i l r P)
    (j : 1≤x) (u : x≤l) :
    pop P (3*a+x) (3*a+(c-2))+2=c-2-x := by
  have := f.sep;have := f.high;have := s.offset
  rw [shortTwo (l:=3*a+l) (r:=3*a+r) (by omega) (by omega) (by omega)
    (by intro z j h;rw [f.mask _ (by omega) h];omega)]
  omega

theorem Double.switch (s : Size a c) (law : Switch.Law a c) (f : Double a c i l r P)
    (sp : Special c l r) : ¬Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := f.long s
  have := f.low;have := f.sep;have := f.high
  unfold Special Inner at sp
  let q := if l%2=1 then l else l-1
  have qq : 1≤q ∧ q≤l ∧ q%2=1 ∧ q+3≤r+1 := by unfold q;split <;> omega
  let j := c-1+q
  have jv : j=c-1+q := rfl
  let Q := cut a c P (a+j)
  have y : ∀ z, 3*a≤z → (Q z ↔ P z ∧ 3*a+q≤z ∧ z<3*a+j) := by
    intro z h;unfold Q cut;apply and_congr_right;intro _;unfold D;omega
  have cnt : pop Q (3*a) (3*a+(c-2))=pop P (3*a+q) (3*a+(c-2)) := by
    rw [Gap.add _ (j:=3*a+q) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z l r p;have := (y _ l).mp p;omega),Nat.zero_add]
    apply popEq;intro z l h;rw [y _ (by omega)]
    exact and_iff_left (by omega)
  have t := f.lowParity s qq.1 qq.2.1
  apply Hall.done (y:=a+j) (f.fullB _ (by omega) (by omega))
  apply law (P:=Q) (q:=q) (v:=r+1)
  refine ⟨f.toFrame.keep (by omega),qq.1,qq.2.2.1,qq.2.2.2,by omega,by omega,?_,?_,
    fun _ p h=>((y _ h).mp p).2,by omega,?_,?_⟩
  · intro z l h;unfold Q cut;rw [and_iff_right (f.fullB _ l h)];unfold D;omega
  · intro z l h;unfold Q cut;unfold D
    exact ⟨by omega,fun g=>⟨f.before s l (by omega),by omega⟩⟩
  · rw [Gap.add _ (j:=3*a+(c-1)) (by omega) (by omega),
      pop0 (l:=3*a+(c-2)) (by intro z l h p;exact f.pin ((show z=3*a+(c-2) by omega) ▸ p.1)),
      popfull (l:=3*a+(c-1)) (by
        intro z l h;rw [y _ (by omega)]; exact ⟨f.fullD _ l (by omega) (by omega),by omega⟩)]
    omega
  by_cases e : l%2=1
  · have u : q=l := by simp [q,e]
    left;intro z b w;rw [y _ b,f.mask _ b (by omega)];omega
  have u : q=l-1 := by simp [q,e]
  right;refine ⟨by omega,?_⟩;intro z b w;rw [y _ b,f.mask _ b (by omega)];omega

theorem Chip.dMoves (s : Size a c) (f : Chip a c i 4 t false P) (sw : Switch.Law a c)
    (law : DoubleLaw a c) (l : 0<x) (h : x<c-2) : Quiet a c P (3*a+x) := by
  have := s.width;have := s.offset
  intro u
  have m := f.double s l h (Ne.symm (fun e=>((f.gap _ (by omega) (by omega)).mp u.1) (by omega)))
  by_cases d : Special c (min t x) (max t x)
  · exact m.switch s sw d u.2
  exact refute (y:=3*a-1)
    ⟨survives (f.stamp.has .x rfl) (by omega) (by omega),
      law (m.last s) d (fun p=>p.2 (.inl rfl))⟩ u

#print axioms Chip.dMoves

end
end NearPass.Index
