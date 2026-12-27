import NearLineMiddleRidgeTwoEnds
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1600000



theorem Four.edge (s : Size a c) (f : Four a c P) (l : 3≤i) (u : i<c-3) :
    won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  let Q:=duo a c P (a+i) (a+1)
  have w:=f.b0 s (a+i) (by omega) (by omega) (by omega)
  have e:=f.b0 s (a+1) (by omega) (by omega) (by omega)
  have eq (z) (l : a≤z) (v : z<2*a) : Q z ↔ z≠a+(c-2) ∧ z≠a+i ∧ z≠a+1 := by
    unfold Q;rw [duoBefore (by omega) (by omega),f.row z l v]
  have co (z) (j : 2*a≤z) : Q z ↔ z=2*a ∨ z=3*a-1 := by
    unfold Q;rw [duoEq,f.col _ j];unfold D;omega
  have n : above a Q+2=above a P :=duoCount w e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have m : U a Q (c-2)+2=U a P (c-2) :=duoCount w e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have :=f.ne s;have :=f.low s
  apply done (survives e (by omega) (by omega))
  exact Apex.Edge.works s (P:=Q) ⟨duoFrame f.toFrame (by omega) (by omega),
    (eq _ (by omega) (by omega)).mpr (by omega),fun p=>p.2 (.inl rfl),
    (eq _ (by omega) (by omega)).mpr (by omega),
    fun _ l h=>(eq _ (by omega) h).mpr (by omega),(co _ (by omega)).mpr (by omega),
    (co _ (by omega)).mpr (by omega),fun _ p h=>(co _ h).mp p,by omega,by omega,
    fun p=>((eq _ (by omega) (by omega)).mp p).1 rfl⟩

theorem Four.win (s : Size a c) (f : Four a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have p :=f.b0 s (2*a-1) (by omega) (by omega) (by omega)
  have q :=(f.col (2*a+2) (by omega)).mpr (by omega)
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨z,w,g⟩
  by_cases t : z<a
  · exact LowC.lowQuiet s (lowLaw s) (Table.highRule s) f.toFrame (f.b0 s _ (by omega) (by omega) (by omega))
      (fun _=>f.b0 s _ (by omega) (by omega) (by omega)) (f.low s) _ t ⟨w,g⟩
  by_cases v : z=a+(c-3) ∨ z=3*a-1
  · rcases v with rfl|rfl
    · exact (recursion.mp g).2 ⟨_,(f.pair s).1⟩
    exact (recursion.mp g).2 ⟨_,(f.pair s).2⟩
  by_cases b : z=2*a
  · subst z;exact f.origin s g
  by_cases h : 2*a<z
  · have := (f.col _ (by omega)).mp w
    exact (recursion.mp g).2 ⟨_,(f.middle s h (by omega) w (y:=a+(c-1)) (by omega) (by omega)).1⟩
  by_cases j : z=2*a-1
  · subst z;exact f.last s g
  by_cases r : z=2*a-2
  · subst z;exact f.pen s g
  by_cases e : a+(c-2)<z
  · exact (recursion.mp g).2 ⟨_,(f.middle s (by omega) (by omega) q e (by omega)).2⟩
  have := (f.row _ (by omega) (by omega)).mp w
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  by_cases o : 3≤i ∧ i%2=1
  · exact f.edge s (by omega) (by omega) g
  refine LowC.hitLow s (lowLaw s) f.toFrame (f.low s) (by omega) (Guarded.lastH s p) p (by omega) w
    (f.b0 s _ (by omega) (by omega) (by omega)) ((f.col _ (by omega)).mpr (by omega)) ?_ g
  by_cases u : i≤1
  · unfold T;rw [popfull (by intro z l h;exact (f.col _ l).mpr (by omega))];omega
  have n : T a P i+1=2*a+i-2*a :=cutCount (x:=2*a+1) (by omega) (by omega)
    (by intro z l h;rw [f.col _ l];omega)
  omega

#print axioms Four.win
end
end NearPass.Index.Cliff
