import FanFifthYOnly
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
theorem Start.next (s : Bounds a c k m) (p : Start a c k m i P) (v : P x) (l : 4*a<x) :
    ∃ y, cut a c P x y ∧ Start a c k m i (duo a c P x y) := by
  have := s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.d
  have go (y) (u:4*a<y) (h:cut a c P x y)
      (e:pop (duo a c P x y) (4*a+1) (4*a+i)%2=0)
      (b:pop (duo a c P x y) (4*a+k+i+1) (4*a+k+m)%2=0) :
      Start a c k m i (duo a c P x y) := by
    refine ⟨⟨kept s.toSize p.f (by omega) (by omega),p.lo,p.hi,p.clear,p.none,p.par,?_,
      fun z t=>p.b _ t.1.1,e⟩,p.d,b⟩
    have top:duo a c P x y (4*a) ↔ P (4*a):=
      ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
    intro j t;rw [top];unfold duo cut D;rw [p.q j t];unfold mark
    by_cases v:P (4*a) <;> simp [v] <;> omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rcases p.b _ v with f|f
  · obtain ⟨y,t,b,wy,d⟩:=popOther (by omega) (by omega) v p.e
    have h:cut a c P (4*a+j) y:=⟨wy,by unfold D;omega⟩
    refine ⟨y,h,go _ (by omega) h ?_ ?_⟩
    · have :=removeTwo v h (by omega) (by omega) t b (by omega); have :=p.e;omega
    rw [popEq (Q:=P)];exact p.right
    intro z i j;exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  obtain ⟨y,t,b,wy,d⟩:=popOther (by omega) (by omega) v p.right
  have h:cut a c P (4*a+j) y:=⟨wy,by unfold D;omega⟩
  refine ⟨y,h,go _ (by omega) h ?_ ?_⟩
  · rw [popEq (Q:=P)];exact p.e
    intro z i j;exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have :=removeTwo v h (by omega) (by omega) t b (by omega); have :=p.right;omega
theorem Start.rest (s : Bounds a c k m) (p : Start a c k m i P) (g:evenSide a c k m)
    (t:¬P (4*a)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction e : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=p.d
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    by_cases d:x≤3*a
    · exact Narrow.allLow s p.f ((p.shape (j:=0) s (by omega)).mpr (by omega))
        ((p.shape s (by omega)).mpr (by omega)) ((p.shape s (by omega)).mpr (by omega))
        x d ⟨v,r⟩
    by_cases a₀:x=4*a
    · subst x;exact t v
    by_cases b:x<4*a
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      have y:=(p.shape s (by omega)).mp v
      simp only [t,and_false,or_false] at y
      by_cases a₁:j=1
      · subst j;exact ((p.early s g (j:=2) (by omega) (by omega)).flip
          (by unfold D;omega)).reject ⟨v,r⟩
      by_cases h:j<i
      · exact (p.early s g (by omega) h).reject ⟨v,r⟩
      exact high s p.toMidBase p.d (by omega) y.2 ⟨v,r⟩
    obtain ⟨y,q,h⟩:=p.next s v (by omega)
    have u:x<5*a:=by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
      have :=p.b _ v;omega
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) v
      (fun p=>p.1.2 (.inl rfl)) (5*a) u
    exact (recursion.mp r).2 ⟨y,q,ih _ (e ▸ dec) h (fun v=>t v.1.1) rfl⟩

#print axioms Start.rest
end
end Screen.DuoPass.FanFifth
