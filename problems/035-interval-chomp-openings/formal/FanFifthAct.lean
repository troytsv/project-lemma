import FanFifthFlip
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem removeTwo {l b : Nat} (p : P x) (q : cut a c P x y) (lx : l≤x) (ux : x<b)
    (ly : l≤y) (uy : y<b) (w : b≤l+a) :
    pop (duo a c P x y) l b+2=pop P l b := by
  have d (Q : Board) (t) (u:l≤t) (v:t<b) (h:Q t):=
    popDrop (Q:=cut a c Q t) u v h (by
      intro z i j; exact ⟨fun p=>⟨p.1,by have :=p.2;unfold D at this;omega⟩,fun p=>⟨p.1,by unfold D;omega⟩⟩)
  have :=d _ _ lx ux p
  have :=d _ _ ly uy q
  unfold duo;omega

theorem Split.next (s : Bounds a c k m) (p : Split a c k m i P) (v : P x) (l : 4*a<x) :
    ∃ y, cut a c P x y ∧ Split a c k m i (duo a c P x y) := by
  have := s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.d
  have go (y) (u:4*a<y) (h:cut a c P x y)
      (e:pop (duo a c P x y) (4*a+1) (4*a+i)%2=0)
      (b:pop (duo a c P x y) (4*a+k+i+1) (4*a+k+m)%2=0) :
      Split a c k m i (duo a c P x y) := by
    refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.d,?_,
      ⟨⟨p.top,by unfold D;omega⟩,by unfold D;omega⟩,fun z t=>p.stop _ t.1.1,e,b⟩
    intro j t;unfold duo cut D;rw [p.q j t];omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rcases p.stop _ v with f|f
  · obtain ⟨y,t,b,wy,d⟩:=popOther (by omega) (by omega) v p.left
    have h:cut a c P (4*a+j) y:=⟨wy,by unfold D;omega⟩
    refine ⟨y,h,go _ (by omega) h ?_ ?_⟩
    · have :=removeTwo v h (by omega) (by omega) t b (by omega); have :=p.left;omega
    rw [popEq (Q:=P)];exact p.right
    intro z i j;exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  obtain ⟨y,t,b,wy,d⟩:=popOther (by omega) (by omega) v p.right
  have h:cut a c P (4*a+j) y:=⟨wy,by unfold D;omega⟩
  refine ⟨y,h,go _ (by omega) h ?_ ?_⟩
  · rw [popEq (Q:=P)];exact p.left
    intro z i j;exact ⟨fun w=>w.1.1,fun w=>⟨⟨w,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have :=removeTwo v h (by omega) (by omega) t b (by omega); have :=p.right;omega

def Cross (a c k m : Nat) :=
  ∀ i P, Split a c k m i P → ∀ j, 2≤j → j<k+m → j≠i → ¬goodAt a c off P (3*a+j)

theorem sides (s : Bounds a c k m) (g : Cross a c k m) : SideLaw a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  intro i P p
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind _ ih =>
    have :=p.d
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,v,r⟩
    by_cases d:x≤3*a
    · exact p.guard s d ⟨v,r⟩
    by_cases b:x=4*a
    · subst x; exact (p.flip s).reject ⟨v,r⟩
    by_cases e:x=3*a+1
    · subst x; exact ((p.flip s).flip (by unfold D;omega)).reject ⟨v,r⟩
    by_cases l:x<4*a
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
      have z:=(p.q j (by omega)).mp v
      exact g _ _ p j (by omega) (by omega) z.1 ⟨v,r⟩
    obtain ⟨y,q,h⟩:=p.next s v (by omega)
    have u:x<5*a:=by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
      have :=p.stop _ v;omega
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) v
      (fun p=>p.1.2 (.inl rfl)) (5*a) u
    exact (recursion.mp r).2 ⟨y,q,ih _ (t ▸ dec) _ h rfl⟩

#print axioms sides
end
end Screen.DuoPass.FanFifth
