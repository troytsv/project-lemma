import StrandCradleGrid
namespace Interval.Strand
noncomputable section
variable {a c x : Nat} {P : Board}

theorem Cradle.pocket (s : Size a c) (g : Cradle a c P) (l : a+3≤x) (r : x<a+c-2) :
    Loss a c (mark a) (duo a c P x (c-2)) := by
  have :=s.line;have :=s.bound;have :=s.even
  have k (z : Nat) : duo a c P x (c-2) z ↔
      must a c z ∨ (3≤z ∧ z<c-2) ∨ (a+3≤z ∧ z<a+c-2 ∧ z≠x) := by
    rw [g.regular (by intro t u;unfold midRing capRing at u;unfold Gone D;omega)]
    unfold must baseRing Gone D;omega
  apply Pocket.loss s
  refine ⟨fun z h => (k z).mpr (.inl h),fun z h=>by rw [k] at h;unfold must at h ⊢;omega,
    .inl ((k _).mpr (.inr (.inl (by omega)))),?_,?_⟩
  · rw [popfull (by intro z u v;exact (k z).mpr (.inr (.inl ⟨u,v⟩)))];omega
  have h := popDrop (Q:=duo a c P x (c-2)) (P:=fun _ => True) l r trivial
    (by intro z i j;rw [k,true_and];unfold must;omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at h;omega

theorem Cradle.endBit (s : Size a c) (g : Cradle a c P) (l : 2*a-c+3≤x) (r : x<2*a) :
    Loss a c (mark a) (duo a c P x 2) := by
  have :=s.line;have :=s.bound;have :=s.even
  have k (z : Nat) : duo a c P x 2 z ↔
      z=0 ∨ z=1 ∨ (3≤z ∧ z≤c) ∨ z=a-1 ∨ z=a ∨ (2*a-c+3≤z ∧ z<2*a ∧ z≠x) := by
    rw [g.regular (by intro t u;unfold midRing capRing at u;unfold Gone D;omega)]
    unfold baseRing Gone D;omega
  apply Hinged.loss (i:=1) s
  refine ⟨by decide,fun u => by rw [k] at u;omega,fun z q => by rw [k] at q;omega,
    ⟨(k _).mpr (.inl rfl),(k _).mpr (.inr (.inl rfl)),(k _).mpr (by omega),(k _).mpr (by omega)⟩,by rw [k,k];omega,.inl (by rw [k];omega),?_,?_⟩
  · rw [popfull (by intro z u v;rw [k];omega)];omega
  have h := popDrop (Q:=duo a c P x 2) (P:=fun _ => True) l r trivial
    (by intro z i j;rw [k,true_and];omega)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at h;omega

theorem Cradle.tip (s : Size a c) (g : Cradle a c P) :
    Loss a c (mark a) (duo a c P (a-1) 0) := by
  have :=s.line;have :=s.bound;have :=s.even
  obtain ⟨e,h⟩ : ∃ e, (P (2*a-c+1) ∧ e=2*a-c+1) ∨
      (¬P (2*a-c+1) ∧ e=2*a-c+3) := by
    by_cases b : P (2*a-c+1)
    · exact ⟨_,.inl ⟨b,rfl⟩⟩
    exact ⟨_,.inr ⟨b,rfl⟩⟩
  have o : e=2*a-c+1 ∨ e=2*a-c+3 := h.imp And.right And.right
  have eq (z : Nat) : duo a c P (a-1) 0 z ↔ (1≤z ∧ z≤c) ∨ (e≤z ∧ z<2*a-1) := by
    rw [duo_eq];unfold Gone D
    have v:=g.ends s
    by_cases b : z=2*a-c+1 ∨ z=2*a-c+2
    · have k : P z ↔ P (2*a-c+1) := by rcases b with rfl|rfl;exact Iff.rfl;exact v.symm
      rw [k]
      rcases h with ⟨p,r⟩|⟨p,r⟩ <;> simp [p] <;> omega
    constructor
    · rintro ⟨q,u⟩
      have := g.zone _ q
      unfold baseRing midRing capRing at this;omega
    intro u;exact ⟨g.stock _ (by unfold baseRing;omega),by omega⟩
  apply Plain.loss s
  refine ⟨fun z q=> by rw [eq] at q;omega,by rw [eq,eq];omega,
    fun d => by rw [eq] at d;omega,.inl (by rw [eq];omega),?_,?_⟩
  · rw [popfull (by intro z l r;rw [eq];omega)];omega
  rw [Rim.popAdd _ (show 2*a-c+1≤e by omega) (by omega),
    pop0 (r:=e) (by intro z l r;rw [eq];omega),
    Rim.popAdd _ (show e≤2*a-1 by omega) (by omega),
    popfull (by intro z l r;rw [eq];omega),pop0 (by intro z l r;rw [eq];omega)]
  omega
#print axioms Cradle.pocket
#print axioms Cradle.endBit
#print axioms Cradle.tip
end
end Interval.Strand
