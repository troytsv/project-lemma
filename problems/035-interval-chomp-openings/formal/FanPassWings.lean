import FanPassSolo
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem clearF (s : Size a c) (g : Legal a c P)
    (q : P y) (lo : 2*a+1-c≤y) (hi : y<2*a-1) :
    P (a-c-1) ∧ P (a-c-2) := by
  have := s.width;have := s.offset
  constructor <;> exact forceA s g q (by omega) (by unfold D;omega)

theorem wings (s : Size a c) (g : Legal a c P) (h : shape a c i P)
    (r : ∀ y, P y → rim a c i y) (f : far a c i P%2=0) : Lose a c P := by
  have := s.width;have := s.offset
  apply rule (I:=fun Q => shape a c i Q ∧ (∀ y, Q y → rim a c i y) ∧ far a c i Q%2=0)
    g (by intro z p;have := r z p;unfold rim at this;omega) ⟨h,r,f⟩
  rintro Q u ⟨h,r,f⟩ ih
  have t := h.1;have z := h.2.1;have kinds := h.2.2
  have short : i≤2 := by omega
  have b : rows a c i Q := by intro y p; have := r y p; unfold rim at this;omega
  by_cases no : ∀ y, Q y → y<2*a+1-c+i
  · have w := coreLoss s u h r no
    cases w with | all safe ans => exact ⟨safe,ans⟩
  have farP : ∃ y, Q y ∧ 2*a+1-c+i≤y := by
    exact Classical.byContradiction fun n => no fun y p => Nat.lt_of_not_ge (fun d => n ⟨y,p,d⟩)
  obtain ⟨v,pv,vl⟩ := farP
  have rv := r v pv;unfold rim at rv
  obtain ⟨j,k⟩ := clearF s u pv (by omega) (by omega)
  refine ⟨?_,?_⟩
  · rintro ⟨_,n|⟨e,m,l⟩⟩
    · exact n z
    rcases kinds with ⟨_,d,_⟩|⟨_,w,_⟩|⟨_,_,_,w,_⟩
    · by_cases a1 : Q 1
      · exact e.mp a1 (d.mp a1)
      exact a1 (e.mpr (mt d.mpr a1))
    · exact m w
    · exact l w
  intro x q
  have d := u.1 _ q;unfold second hole at d
  have rx := r x q;unfold rim at rx
  by_cases et : x=a-1
  · subst x
    apply noT s u (by omega) b _ (by omega)
    intro e
    have w : i=1 ∧ Q a := by
      rcases kinds with ⟨_,_,o⟩|⟨e,w,_⟩|⟨_,_,_,_,o⟩
      · omega
      · exact ⟨e,w⟩
      omega
    have l : low a i Q=1 := popSingle (by omega) (by omega) w.2 (by intros;omega)
    omega
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases ff : 2*a+1-c+i≤x
  · obtain ⟨y,l,m,v,e⟩ := popOther (l:=2*a+1-c+i) (r:=2*a-1) ff (by omega) q f
    have w := survives (a:=a) (c:=c) (x:=x) v e (by omega)
    refine Play.pick w (ih x q y w ⟨h.keep s (.inr (by omega)) q w,fun _ b => r _ b.1.1,?_⟩)
    have := dPop (a:=a) (c:=c) (r:=2*a-1) (by omega) ff (by omega) q
    have := dPop (a:=a) (c:=c) (by omega) l m w
    unfold duo far;unfold far at f;omega
  by_cases p : x=a ∨ x=1 ∧ i=2
  · have n : ground a c (cut a c Q x)%2=0 := by
      rcases p with rfl|⟨rfl,_⟩
      · rw [grSame (by omega)];omega
      have := grDrop (a:=a) (c:=c) q (by omega);omega
    exact takeT s (step u _) tt (by omega) (fun _ v => b _ v.1) n
      (by unfold low;rw [pop0 (by
        rintro y l m ⟨py,dy⟩;have := r _ py;unfold rim at this;unfold D at dy;omega)])
      (by unfold far;rw [popEq (Q:=Q) (by
        intro y l m; exact ⟨fun t => t.1,fun t => ⟨t,by unfold D;omega⟩⟩)];exact f)
  by_cases eb : x=a+1
  · subst x
    have v : Q 1 ∧ ¬Q 2 := by
      rcases kinds with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,o,e,_,_⟩ <;> first | omega | exact ⟨o,e⟩
    exact Play.exit ⟨tt,.inr ⟨iff_of_true (survives v.1 (by omega) (by omega))
      (fun f => v.2 f.1),fun f => by have := r _ f.1;unfold rim at this;omega,gone _ _ _ _⟩⟩
  by_cases e : i=0 ∧ (x=1 ∨ x=2)
  · have w : Q 1 ↔ Q 2 := by rcases kinds with ⟨_,w,_⟩|_ <;> first | exact w | omega
    refine Play.exit ⟨tt,.inr ⟨?_,?_,?_⟩⟩
    · rcases e.2 with rfl|rfl
      · exact iff_of_false (gone _ _ _ _) (fun n => n (survives (w.mp q) (by omega) (by omega)))
      exact iff_of_true (survives (w.mpr q) (by omega) (by omega)) (gone _ _ _ _)
    all_goals intro v;have := r _ v.1;unfold rim at this;omega
  have nx : i=2 → x≠2 := by
    rintro l rfl
    rcases kinds with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,d,_,_⟩ <;> first | omega | exact d q
  have aux : ∃ y, cut a c Q x y ∧ 2<y ∧ y<a-c ∧ (x=a-c-1 ∨ y=a-c-1) := by
    by_cases l : x=a-c-1
    · exact ⟨a-c-2,survives k (by omega) (by omega),by omega,by omega,.inl l⟩
    exact ⟨a-c-1,survives j (by omega) (by omega),by omega,by omega,.inr rfl⟩
  obtain ⟨y,py,l,m,o⟩ := aux
  refine Play.pick py (coreLoss s (pair u _ _) (h.keep s (.inl (by omega)) q py)
    (fun _ b => r _ b.1.1) ?_)
  rintro w ⟨⟨pw,dx⟩,dy⟩
  have := r _ pw;unfold rim at this;unfold D at dx dy;omega
#print axioms wings
end
end Rim.Fans
