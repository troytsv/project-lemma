import CoastPassMixed
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem upperPair (l : 4*a<x) (u : x<5*a+1) (r : 4*a<y) (w : y<5*a+1)
    (p : P x) (q : P y) (d : x≠y) (c : Nat) :
    (∀ z, z≤4*a → (duo a c P x y z ↔ P z)) ∧
    (∀ z, z<5*a+1 → (duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y)) ∧
    (∀ b t, b≤x → x<t → b≤y → y<t → t≤5*a+1 →
      pop (duo a c P x y) b t + 2 = pop P b t) := by
  refine ⟨fun _ _=>⟨fun z=>z.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩,?_,?_⟩
  · intro z h
    simp only [duo,cut,D,and_assoc]
    exact and_congr_right fun _=>by omega
  intro b t h e f g a'
  have s:=popDrop (Q:=cut a c P x) h e p (by
    intro z a b; unfold cut D;exact and_congr_right fun _=>by omega)
  have t:=popDrop (Q:=duo a c P x y) f g (show cut a c P x y from ⟨q,by unfold D;omega⟩) (by
    intro z a b;unfold duo cut D;exact and_congr_right fun _=>by omega)
  omega

def segment (a k n y : Nat) :=
  y≤4*a ∨ (4*a+2≤y ∧ y≤4*a+n) ∨ (4*a+k+1≤y ∧ y<5*a+1)

structure Both (a c k n : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q0 : P (3*a)
  q1 : P (3*a+1)
  same : P (4*a) ↔ P (3*a+k+n)
  cap : ∀ y, P y → segment a k n y
  e : pop P (4*a+2) (4*a+n+1)%2=0
  g : pop P (4*a+k+1) (5*a+1)%2=0
  d : pop (CrestPass.hole a P) 1 (a+1)%2=0
  v : ∀ i, n<i → i≤k → P (3*a+i)
  m : ∃ i, 2≤i ∧ i≤n ∧ ¬P (3*a+i)

theorem derive (sz : Bounds a c k n) (h : Both a c k n P)
    (p : P x) (q : P y)
    (l : 3*a<x) (u : x≤4*a) (r : 3*a<y) (w : y≤4*a) (d : x≠y)
    (f : ∀ t, 4*a+k+1≤t → t<5*a+1 → D a c y t)
    (g : (∀ t, 4*a+2≤t → t≤4*a+n → ¬duo a c P x y t) ∨
      (3*a+1<x ∧ 3*a+1<y ∧ ∀ t, 4*a+2≤t → t≤4*a+n → P t → ¬D a c x t ∧ ¬D a c y t))
    (o : x=3*a+1 ∨ y=3*a+1 → x<3*a+(k+n) ∧ y<3*a+(k+n)) :
    Answer a c P x y := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  let T:=duo a c P x y
  have few : pop (CrestPass.hole a T) (n+1) (k+1)≤2 := by
    apply maxTwo (i:=x-3*a) (j:=y-3*a)
    intro z l u b
    apply Classical.byContradiction
    intro e
    exact b ⟨⟨h.v z l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q0 : T (3*a) := ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩
  have m :=CrestPass.kept sz.toSize h.f (show 3*a≤x by omega) (show 3*a≤y by omega)
  have e :=two l u r w p q d h.d c
  have cap (z) (p : T z) : z≤4*a ∨ (4*a+2≤z ∧ z≤4*a+n) := by
    rcases h.cap _ p.1.1 with p|p|⟨v,b⟩
    · exact .inl p
    · exact .inr p
    exact False.elim (p.2 (f _ v b))
  refine ⟨p,⟨q,by unfold D;omega⟩,?_⟩
  rcases g with b|⟨l₁,l₂,s⟩
  · refine bare sz m q0 (fun z p=>(cap z p).resolve_right (fun g=>b z g.1 g.2 p)) ?_ e few
    by_cases g : x=3*a+1 ∨ y=3*a+1
    · have :=o g
      right
      exact ⟨fun z=>⟨⟨h.same.mp z.1.1,by unfold D;omega⟩,by unfold D;omega⟩,
        fun z=>⟨⟨h.same.mpr z.1.1,by unfold D;omega⟩,by unfold D;omega⟩⟩
    exact .inl ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩
  refine xEven sz m q0 ⟨⟨h.q1,by unfold D;omega⟩,by unfold D;omega⟩ cap ?_ e few
  rw [popEq (Q:=P)]
  · exact h.e
  intro t i j
  exact ⟨fun q=>q.1.1,fun v=>⟨⟨v,(s t i (by omega) v).1⟩,(s t i (by omega) v).2⟩⟩

theorem centerReply (sz : Bounds a c k n) (h : Both a c k n P)
    (p : P x) (l : 3*a<x) (u : x≤4*a)
    (g : x≤3*a+2 ∨ (∀ t, 4*a+2≤t → t≤4*a+n → P t → ¬D a c x t)) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  obtain ⟨j,b,r,z⟩ : ∃ j, n<j ∧ j≤k ∧ x≠3*a+j := by
    by_cases m : x=3*a+(n+1)
    · exact ⟨n+2,by omega,by omega,by omega⟩
    exact ⟨n+1,by omega,by omega,m⟩
  apply Answer.reject (y:=3*a+j)
  refine derive sz h p (h.v _ b r) l u (by omega) (by omega) z
    (by intro t u v;unfold D;omega) ?_ (by omega)
  by_cases w : x≤3*a+2
  · exact .inl (by intro t u v p;exact p.1.2 (by unfold D;omega))
  exact .inr ⟨by omega,by omega,fun t u v p=>⟨(g.resolve_left w) t u v p,by unfold D;omega⟩⟩


#print axioms centerReply
end
end Screen.Coast.Narrow.Tandem
