import ArchRelayTwins
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem edgeLeft (s : Size a c n n) (f : Edge a c n P) :
    Answer a c P (2*a) (a+2) := by
  have :=s.offset;have :=s.sum;have :=s.odd;have :=s.big;have :=s.wide
  let Q:=cut a c P (2*a)
  have y : Q (2*a+1) := ⟨(f.points _ (by omega)).mpr (by omega),by unfold D;omega⟩
  have z : ¬Q (3*a) := fun p=>p.2 (by unfold D;omega)
  have v:=popfull (P:=Q) (l:=2*a+n+(2+1)) (r:=3*a) (by
    intro i l h;exact ⟨(f.points _ (by omega)).mpr (by omega),by unfold D;omega⟩)
  refine ⟨(f.points _ (by omega)).mpr (by omega),generator s (f.toReady.keep s (Nat.le_refl _)) (d:=true) ?_
    (top s s.odd ⟨(f.points _ (by omega)).mpr (by omega),by unfold D;omega⟩) ?_ (by rw [bit0 z];decide)⟩
  · intro i l _ p e
    have w : i=2*a+1 := by
      have m:i≠2*a :=fun v=>p.2 (.inl v.symm)
      by_cases g : 2*a+1<i
      · exact False.elim (e _ (by omega) g y)
      omega
    simp;omega
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [v];simp;omega
  · rw [Nat.add_zero,popSingle (by omega : 2*a≤2*a+1) (by omega : 2*a+1<2*a+2) y
      (by intro i l h p;have m:i≠2*a:=fun v=>p.2 (.inl v.symm);omega)]
    rfl
  rw [pop0 (by intro i l h p;exact p.2 (by unfold D;omega))]
  rfl

theorem Edge.count (s : Size a c n n) (h : Edge a c n P) :
    pop P (2*a) (3*a)+2=a := by
  have :=s.sum;have :=s.offset;have :=s.big
  let L : Pos:=fun z=>z≠2*a+2
  have e:=popDrop (P:=fun _=>True) (Q:=L) (by omega : 2*a≤2*a+2)
    (by omega : 2*a+2<3*a) trivial (by
      intro z b u;simp only [L,true_and])
  rw [popfull (fun _ _ _=>trivial)] at e
  have f:=popDrop (P:=L) (Q:=P) (by omega : 2*a≤2*a+n+1)
    (by omega : 2*a+n+1<3*a) (by unfold L;omega) (by
      intro z b u;rw [h.points z b];unfold L; omega)
  omega

theorem third (s : Size a c n n) (h : Edge a c n P) (f : Foundation a c n n)
    (l : 2*a+3≤x) (r : x≤2*a+n) :
    Answer a c P x (4*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd
  let Q:=duo a c P x (4*a+1)
  have p : P x := (h.points _ (by omega)).mpr (by omega)
  have q : ∀ y, 3*a≤y → y<4*a → (Q y ↔ y<3*a+2) := by
    intro y b e;unfold Q;rw [h.after (by omega)]; unfold D;omega
  refine ⟨p,⟨(h.points _ (by omega)).mpr (by omega),by unfold D;omega⟩,f Q ?_⟩
  have g : ∀ y, 2*a≤y → y<3*a → y≠2*a+2 → y≠2*a+n+1 → y≠x → Q y := by
    intro y b e u d v;unfold Q;rw [h.after b];unfold D;omega
  refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),?_,
    g _ (by omega) (by omega) (by omega) (by omega) (by omega),?_,?_,
    fun _=>(q _ (by omega) (by omega)).mpr (by omega),?_,?_⟩
  · intro z u
    have b:=u.1.1; have c₁:=u.2
    by_cases e : 2*a≤z
    · rw [h.points z e] at b;unfold D at c₁;omega
    omega
  · exact iff_of_true (g _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (g _ (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i d e;exact g _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · have v:=h.count s
    have w:=popDrop (Q:=Q) (by omega : 2*a≤x) (by omega : x<3*a) p (by
      intro y b e;unfold Q duo cut D;constructor
      · intro z;exact ⟨z.1.1,fun u=>z.1.2 (.inl u.symm)⟩
      rintro ⟨z,i⟩;exact ⟨⟨z,by omega⟩,by omega⟩)
    omega
  rw [Rim.popAdd Q (by omega : 3*a≤3*a+2) (by omega : 3*a+2≤4*a),
    popfull (by intro y b e;exact (q y b (by omega)).mpr e),
    pop0 (by intro y b e u;have :=(q y (by omega) e).mp u;omega)]
  omega
#print axioms edgeLeft
#print axioms third
end Relay
end
end Current.Wide.Arch

