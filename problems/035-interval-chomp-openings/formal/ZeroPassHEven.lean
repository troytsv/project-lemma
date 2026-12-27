import ZeroPassHBase
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Station.quiet (s : Bounds a c k m) (p : Station a c k m i P)
    (e : i%2=0) (l : 1≤t) (u : t<a) (d : t≠3) (g : P (3*a+t)) :
    Answer a c P (3*a+t) (3*a+3) := by
  have :=s.sum;have :=s.w;have :=s.l;have :=s.offset;have :=p.hi
  let R:=play2 a c t 3 P
  obtain ⟨f,q,cap,ev,tip⟩:=p.after s l u d g
  have stop (y) (v : R y) : y<4*a := by
    apply Nat.lt_of_not_ge;intro b
    have :=(tip.mp (by rwa [←cap y v b])).1;omega
  have q0 : R (3*a):=(q 0 (by omega)).mpr ⟨p.q0,by omega⟩
  have even : hs a R%2=0:=ev.trans e
  refine ⟨g,⟨p.base _ (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off R
  by_cases term : t=1 ∧ i<m
  · obtain ⟨rfl,b⟩:=term
    apply (black (i:=i) s f q0 stop even _ p.lo b (fun r=>p.gap r.1.1) _ _).mpr e
    · rw [pop0 (fun z l u b=>b ((q _ (by omega)).mpr ⟨p.base _ (by omega),by omega⟩))];omega
    · exact fun z l u=>(q _ (by omega)).mpr ⟨p.run z l u,by omega⟩
    intro z l u
    exact (q z (by omega)).trans (and_iff_right (p.base _ (by omega)))
  obtain ⟨b,h,k₁,k₂⟩ : ∃ b,m<b ∧ b≤k ∧ b≠t := ⟨if t=k then k-1 else k,by split <;> omega⟩
  refine Narrow.bareAny s f q0 (fun _ p=>Nat.le_of_lt (stop _ p)) ?_ even
    ⟨b,h,k₁,(q b (by omega)).mpr ⟨p.base b k₁,by omega⟩⟩
  by_cases z : t=1
  · have g : m=i:=by omega
    right;rw [Nat.add_assoc,g]
    exact iff_of_false (fun p=>Nat.lt_irrefl _ (stop _ p)) (fun b=>p.gap b.1.1)
  exact .inl ((q _ (by omega)).mpr ⟨p.q1 s,by omega⟩)

theorem lowH (s : Bounds a c k m) (p : Station a c k m i P) (u : x≤3*a) :
    ¬goodAt a c off P x := by
  have :=s.w;have :=s.l
  exact Narrow.allLow s p.f p.q0 (p.q1 s) (p.base (k-1) (by omega)) x u

theorem evenH (s : Bounds a c k m) (p : Station a c k m i P) (e : i%2=0) :
    Loss a c off P := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,g,w⟩
    by_cases v : 4*a≤x
    · have u : 4*a+3≤x ∧ x≤4*a+k+3:=(p.cap _ g v).resolve_left fun h=>
        (by have :=p.tip.mp (h ▸ g);omega)
      obtain ⟨y,b,r⟩:=p.later s g u.1
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) g
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact (Interval.recursion.mp w).2 ⟨y,b,ih _ (n ▸ dec) r rfl⟩
    by_cases l : x≤3*a
    · exact lowH s p l ⟨g,w⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases q : j=3
    · subst j
      exact ((p.quiet s e (t:=2) (by omega) (by omega) (by omega)
        (p.base 2 (by omega))).flip (by unfold D;omega)).reject ⟨g,w⟩
    exact (p.quiet s e (by omega) (by omega) q g).reject ⟨g,w⟩

#print axioms evenH

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
