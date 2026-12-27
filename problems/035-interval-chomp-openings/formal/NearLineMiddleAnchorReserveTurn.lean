import NearLineMiddleAnchorReserveBase
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Trim (a c i j : Nat) (P Q : Board) : Prop where
  frame : Frame a c Q
  B : ∀ z,a≤z → z<2*a → (Q z ↔ P z ∧ (z<a+i ∨ a+j≤z))
  C : ∀ z,2*a≤z → z<3*a → (Q z ↔ z<2*a+i)
  roof : ∀ z,Q z → z<3*a+i

theorem Panel.trim (s : Size a c) (f : Panel a c r P)
    (l : 1≤i) (d : i<j) (u : j≤r) (e : j%2=r%2) (v : Trim a c i j P Q) :
    Panel a c i Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  have lo : ∀ z,a≤z → z<a+i → Q z := by
    intro z b t;obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le b
    exact (v.B _ b (by omega)).mpr ⟨f.prefixB y (by omega),.inl t⟩
  refine ⟨v.frame,l,by omega,f.high.same (fun z b t=>(v.B z (by omega) t).trans
    (and_iff_left (by omega))),fun _ _=>lo _ (by omega) (by omega),
    fun _ p=>by have := (v.B _ (by omega) (by omega)).mp p;omega,?_,v.C,v.roof⟩
  intro z b n
  have m : i≤z := by
    rcases n with n|n
    · omega
    apply Classical.byContradiction;intro q;exact n (lo _ (by omega) (by omega))
  unfold U
  rw [Gap.add _ (j:=a+i) (by omega) (by omega),popfull lo]
  by_cases h : z≤j
  · rw [pop0 (l:=a+i) (fun x b h p=>by have := (v.B _ (by omega) (by omega)).mp p;omega)]
    omega
  have p : z=c-3 ∨ ¬P (a+z) := n.imp id (fun n g=>n ((v.B _ (by omega) (by omega)).mpr ⟨g,by omega⟩))
  have t:=f.balance z b p;have := f.front u
  unfold U at t this
  rw [Gap.add _ (j:=a+j) (by omega) (by omega)] at t
  rw [Gap.add _ (l:=a+i) (j:=a+j) (by omega) (by omega),
    pop0 (l:=a+i) (fun x b h p=>by have := (v.B _ (by omega) (by omega)).mp p;omega),
    popEq (l:=a+j) (Q:=P) (fun x b _=>(v.B x (by omega) (by omega)).trans (and_iff_left (by omega)))]
  omega

theorem Stage.moved (s : Size a c) (f : Stage a c r u P)
    (l : 1≤i) (d : i<j) (b : j≤r) (e : j%2=r%2) (v : Trim a c i j P Q)
    (tag : (w=i ↔ i%2=r%2 ∨ j=r ∧ u≠r))
    (md : w=i ∨ (w+2≤i ∧ i≤w+3 ∧ Q (3*a+w)))
    (endD : ∀ z,3*a+w<z → ¬ Q z) (run : Run Q (3*a) (3*a+w))
    (last : j=r → (i%2=r%2 → u=r)) : Stage a c i w Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  refine ⟨f.toPanel.trim s l d b e v,md,endD,run,?_⟩
  rintro x ⟨a1,p,n⟩
  have bx : x≤c-3 := by
    apply Classical.byContradiction;intro g
    exact n (c-3) (by omega) (by omega)
      ((v.B _ (by omega) (by omega)).mpr ⟨f.high.edge s,by omega⟩)
  obtain ⟨p,q⟩:=(v.B _ (by omega) (by omega)).mp p
  by_cases m : j<r
  · have : x≤j := by
      apply Classical.byContradiction;intro g
      exact n _ (by omega) (Nat.lt_of_not_ge g)
        ((v.B _ (by omega) (by omega)).mpr ⟨f.prefixB j m,by omega⟩)
    omega
  have g := f.test x ⟨by omega,p,fun z l u p=>n z (by omega) u
    ((v.B _ (by omega) (by omega)).mpr ⟨p,by omega⟩)⟩
  have := last (by omega)
  omega
end
end NearPass.Anchor.Reserve
