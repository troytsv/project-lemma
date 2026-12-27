import GapPassPairPlay
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000


theorem stable (s : Bounds a c k n) {v : Bool} (b : Frame a c n P v) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction r : count P (6*a) using Nat.strongRecOn generalizing P v with
  | ind t ih =>
    have next {x} (u : 3≤x) (h : x<n) (p : P (3*a+x)) :
        ∃ y, Answer a c P (3*a+x) y ∧ (v=true → y=5*a+1) := by
      obtain ⟨y,w,d,g,eq⟩:=middle s b u h p
      have dec := size_down (Q:=duo a c P (3*a+x) y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact ⟨y,⟨p,⟨w,d⟩,ih _ (r ▸ dec) g rfl⟩,eq⟩
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨y,p,d⟩
    by_cases l : y≤3*a
    · exact Frame.lower s b y l ⟨p,d⟩
    by_cases h : 4*a≤y
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
      rcases (b.top i).mp p with g|eq|⟨rfl,u⟩
      · have : i=0 ∨ i=1 := by omega
        rcases this with rfl|rfl
        · cases v
          · exact (lowX s b rfl).reject ⟨p,d⟩
          exact (lowQ s b rfl).reject ⟨p,d⟩
        cases v
        · exact ((lowX s b rfl).flip (by unfold D;omega)).reject ⟨p,d⟩
        exact (lowB s b rfl).reject ⟨p,d⟩
      · rw [eq,show 4*a+a=5*a by omega] at p d
        cases v
        · exact ((oneB s b rfl).flip (by unfold D;omega)).reject ⟨p,d⟩
        exact ((lowB s b rfl).flip (by unfold D;omega)).reject ⟨p,d⟩
      obtain ⟨y,h,r⟩:=next (x:=3) (by omega) (by omega) (b.full u _ (by omega) (by omega))
      rw [r u,show 5*a+1=4*a+(a+1) by omega] at h
      exact (h.flip (by unfold D;omega)).reject ⟨p,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
    by_cases one : j=1
    · subst j;cases v
      · exact (oneB s b rfl).reject ⟨p,d⟩
      exact ((lowQ s b rfl).flip (by unfold D;omega)).reject ⟨p,d⟩
    by_cases hi : n<j
    · cases v
      · exact (farX s b rfl hi (by omega)).reject ⟨p,d⟩
      exact (farQ s b rfl hi (by omega)).reject ⟨p,d⟩
    have t : j≠2 := fun e=>b.q2 (e ▸ p)
    have w : j≠n := fun e=>b.qn (e ▸ p)
    exact (next (by omega) (by omega) p).choose_spec.1.reject ⟨p,d⟩

theorem pair (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q : ∀ t, t<a → (P (3*a+t) ↔ t≠2 ∧ t≠n))
    (top : ∀ t, P (4*a+t) ↔ t<2 ∨ a≤t ∧ t<a+2) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have m (i) (u : 3≤i) (v : i<n) := (q i (by omega)).mpr (by omega)
  refine stable s (v:=true) ⟨f,(q 0 (by omega)).mpr (by omega),(q 1 (by omega)).mpr (by omega),
    fun p=>((q 2 (by omega)).mp p).1 rfl,fun p=>((q n (by omega)).mp p).2 rfl,
    fun j l u=>(q j u).mpr (by omega),fun _=>m,?_,?_⟩
  · rw [popfull (P:=row a P) m];change _=1;omega
  intro j;rw [top];simp;omega

#print axioms stable
#print axioms pair
end
end Screen.Coast.GapPass
