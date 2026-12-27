import GapPassFrontCount
namespace Screen.Coast.Wing
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CrestPass Narrow Narrow.Shore
namespace Front
variable {u b q : Nat}


def Mirror (a c n : Nat) : Prop := ∀ {P : Board}, Lower a c P →
  (∀ z, 2≤z → z≤n → P (4*a+z) → (∀ r, 2≤r → r<z → ¬P (4*a+r)) → z%2=0) →
  pop P (4*a+2) (5*a+1)%2=0 → Loss a c off P

theorem Sheet.stop (s : Bounds a c k n) (h : Sheet a c k n t u P)
    (l : 2≤j) (w : j≤n) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  rcases h.side s l w with e|e
  · exact (h.pass s l w (by omega : n<n+1) (by omega) (.inl rfl) e).reject
  by_cases d : j≤3
  · exact (h.pass s l w (by omega : n<n+1) (by omega) (.inl rfl)
      (by rw [pop0 (by intro z b v;rw [h.xy z (by omega)];omega)])).reject
  rintro ⟨p,g⟩
  have y:=h.q (3*a+2) (by omega) (by omega)
  let R:=duo a c P (3*a+j) (3*a+2)
  have q (z) (l:3*a≤z) (v:z≤4*a) (b:z≠3*a+j) (m:z≠3*a+2) : R z :=
    ⟨⟨h.q _ l v,by unfold D;omega⟩,by unfold D;omega⟩
  apply (recursion.mp g).2
  refine ⟨_,⟨y,by unfold D;omega⟩,Tandem.bothEven (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    (q _ (by omega) (by omega) (by omega) (by omega)) (q _ (by omega) (by omega) (by omega) (by omega))
    (iff_of_true (q _ (by omega) (by omega) (by omega) (by omega))
      (q _ (by omega) (by omega) (by omega) (by omega))) ?_ ?_ ?_
    (Narrow.two (by omega) (by omega) (by omega) (by omega) p y (by omega) h.opening c)
    (fun _ l u=>q _ (by omega) (by omega) (by omega) (by omega)) ⟨2,by omega,by omega,fun p=>p.2 (.inl rfl)⟩⟩
  · intro z p;have :=h.cap z p.1.1;have :=p.2;unfold D at this;omega
  · rw [pop0 (by intro z l u p;exact p.2 (by unfold D;omega))]
  rw [Gap.add _ (by omega : 4*a+k+1≤4*a+k+j+1) (by omega),
    pop0 (by intro z l u p;exact p.1.2 (by unfold D;omega)),Nat.zero_add,popEq (Q:=P)]
  · exact e
  intro z l u
  exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem Sheet.loss (s : Bounds a c k n) (m : Mirror a c n) (h : Sheet a c k n t u P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.range;unfold bounds at this
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,g⟩
  by_cases l : x≤3*a+1
  · exact h.low s x l ⟨p,g⟩
  by_cases b : x≤3*a+n
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    exact h.stop s (by omega) (by omega) ⟨p,g⟩
  by_cases v : x≤4*a
  · exact h.exitA s x (by omega) v
      ⟨4*a+n+1,by omega,by omega,(h.xy _ (by omega)).mpr (by omega)⟩ ⟨p,g⟩
  by_cases r : x=4*a+4
  · subst x;exact (h.four s).reject ⟨p,g⟩
  have z:=(h.xy x (by omega)).mp p
  let y:=if x=4*a+3 then 4*a+5 else 4*a+3
  have ys : y=4*a+3 ∧ x≠4*a+3 ∨ y=4*a+5 ∧ x=4*a+3 := by unfold y;split <;> omega
  have q := (h.xy y (by omega)).mpr (by omega)
  obtain ⟨k',d,e⟩:=Tandem.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c
  have eq:=e (4*a+2) (5*a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have :=h.e
  apply (recursion.mp g).2
  refine ⟨_,⟨q,by unfold D;omega⟩,m (P:=duo a c P x y)
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),fun z l u=>(k' _ u).mpr (h.q _ l u),
      fun z b=>h.cap _ b.1.1⟩ ?_ (by omega)⟩
  intro z l u p' first
  have w:=(d _ (by omega)).mp p'
  have :=(h.xy _ (by omega)).mp w.1
  have last : duo a c P x y (4*a+4) :=
    (d _ (by omega)).mpr ⟨(h.xy _ (by omega)).mpr (by omega),by omega⟩
  by_cases e : 4<z
  · exact False.elim (first 4 (by omega) e last)
  omega

#print axioms Sheet.loss
end Front
end
end Screen.Coast.Wing
