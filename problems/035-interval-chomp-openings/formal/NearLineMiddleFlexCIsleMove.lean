import NearLineMiddleFlexCIslePoint
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Isle
open Anchor.Reserve Switch Tall
variable {u v q d : Nat}

theorem preserve (s : Size a c) (f : Flex a c i P) (g : 3*a-1≤x ∧ x<3*a+(c-2)) :
    Flex a c i (cut a c P x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.hi
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l t=>survives (f.fullB _ l t) (by omega) (by omega),
    fun _ l t=>⟨fun p=>(f.fullC _ l t).mp p.1,
      fun h=>survives ((f.fullC _ l t).mpr h) (by omega) (by omega)⟩,
    fun _ l t y=>survives (f.fullD _ l t y) (by omega) (by omega)⟩,
    f.wide,fun p=>f.pin p.1,fun _ p=>f.roof _ p.1⟩


def Valid (a c i : Nat) (P : Board) := Four a c i P ∧ Dawn a c P ∧
    weight a c P%2=0 ∧ (Ready a c P ∨ BriefPoint a c P) ∧ ¬Bad a c P

theorem returnFirst (s : Size a c) (f : Valid a c i P)
    (b : j<c-2) (p : P (3*a+j))
    (d : u%2=0) (l : u≤c-6) (full : ∀ z,3*a≤z → z≤3*a+u → P z ∧ z≠3*a+j)
    (gap : ¬(P (3*a+(u+1)) ∧ 3*a+(u+1)≠3*a+j))
    (n : ¬Bad a c (cut a c P (3*a+j)))
    (ih : ∀ Q, weight a c Q<weight a c P → Valid a c i Q → Loss a c off Q) :
    Quiet a c P (3*a+j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨⟨f,z,y,x,m⟩,r,w,rd,_⟩:=f
  let Q := duo a c P (3*a+j) (3*a)
  have low : ∀ i,3*a≤i → i<3*a+(c-2) → (Q i ↔ P i ∧ i≠3*a ∧ i≠3*a+j) := by
    intro i l u;unfold Q;rw [duoEq];unfold D;exact and_congr_right (fun _=>by omega)
  have g := rewire s r rd f.pin b p d l full gap low
  have first := dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2)) (by omega) (by omega) (by omega) p
  have q := full (3*a) (by omega) (by omega)
  have keep0 : cut a c P (3*a+j) (3*a) := ⟨q.1,by unfold D;omega⟩
  have second :=dPop (c:=c) (a:=a) (l:=3*a) (r:=3*a+(c-2)) (by omega) (by omega) (by omega) keep0
  have v : weight a c Q+2=weight a c P := by unfold Q weight duo;omega
  apply refute (y:=3*a)
  refine ⟨keep0,ih Q (by omega) ⟨⟨?_,fun p=>z p.1.1,fun p=>y p.1.1,
    ⟨⟨x,by unfold D;omega⟩,by unfold D;omega⟩,fun h p=>m h p.1.1⟩,g.1,by omega,.inl g.2,?_⟩⟩
  · exact preserve s (preserve s f (by omega)) (by omega)
  apply belowBad s n
  intro x l h;exact and_iff_left (by unfold D;omega)

theorem moving (s : Size a c) (dl : IsleDryLaw a c) (f : Valid a c i P)
    (short : i<a-4)
    (ih : ∀ Q, weight a c Q<weight a c P → Valid a c i Q → Loss a c off Q)
    (b : j<c-2) (p : P (3*a+j)) : Quiet a c P (3*a+j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have q :=preserve s f.1.1 (x:=3*a+j) (by omega)
  by_cases bad : Bad a c (cut a c P (3*a+j))
  · exact fun w=>badWin s q bad w.2
  by_cases early : j=1 ∧ P (3*a)
  · apply returnFirst s f b p (u:=0) (by omega) (by omega) _ _ bad ih
    · intro z l h;rw [show z=3*a by omega];exact ⟨early.2,by omega⟩
    omega
  let Q:=duo a c P (3*a+j) (3*a-1)
  have fq : Flex a c i Q := preserve s q (by omega)
  have n : ¬Bad a c Q := by
    apply belowBad s bad
    intro z l h;exact and_iff_left (by unfold D;omega)
  have low : ∀ i,3*a≤i → i<3*a+(c-2) → (Q i ↔ P i ∧ i≠3*a+j) := by
    intro i l u;unfold Q;rw [duoEq];unfold D;exact and_congr_right (fun _=>by omega)
  have d:=popDrop (P:=P) (Q:=Q) (by omega : 3*a≤3*a+j) (by omega : 3*a+j<3*a+(c-2)) p low
  have w:=f.2.2.1;unfold weight at w
  have odd : pop Q (3*a) (3*a+(c-2))%2=1 := by omega
  obtain ⟨z,l,h,t,g,v,d⟩:=maxTraceOdd (by omega) odd
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le l
  by_cases endpt : Tail a c Q u
  · obtain ⟨⟨f,z,y,x,_⟩,⟨r,b,tr⟩,_⟩:=f
    apply refute (y:=3*a-1)
    refine ⟨⟨x,by unfold D;omega⟩,dl fq short (fun q=>z q.1.1) (fun q=>y q.1.1)
      (fun q=>q.2 (.inl rfl)) n odd (.inr ⟨u,by omega,v,t,endpt⟩) ?_⟩
    intro w
    exact (low _ (by omega) (by omega)).mpr
      ⟨head tr (by omega) w.1.1,fun e=>early ⟨by omega,w.1.1⟩⟩
  obtain ⟨o,u',y,k⟩:=(tailOrInitial s (by omega) t g v
    (fun _=>by rw [←Nat.add_assoc];exact d (by omega)) n).resolve_left endpt
  have high : u≤c-6 := by
    apply Classical.byContradiction;intro w
    apply endpt;left;refine ⟨by omega,?_⟩
    intro z l h;rw [show z=3*a+(u+1) by omega];exact y
  exact returnFirst s f b p o high
    (fun z l h=>(low _ l (by omega)).mp (k _ l h))
    (fun e=>y ((low _ (by omega) (by omega)).mpr e)) bad ih

#print axioms moving
end Isle
end
end NearPass.Index
