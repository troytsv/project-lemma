import EdgeEndsGap
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

variable {j : Nat}

theorem Narrow.recur (s : Size a c) (v : Narrow a c t j P) (l : t+2<j) :
    Narrow a c (t+2) j (duo a c P t (t+1)) := by
  have := s.width; have := s.offset
  have tl := v.mn.1; have jr := v.j2; have e := v.evenT
  have h := (sameHeads (P:=P) (x:=t) (y:=t+1) s (by omega) (by omega) (by omega) (by omega)).1.trans v.side
  have al : AllLow a c (duo a c P t (t+1)) := (v.al.high s (by omega)).high s (by omega)
  have b : Below a c (2*a) (duo a c P t (t+1)) := (v.b.after _).after _
  have gap : Gap a c (t+2) j (duo a c P t (t+1)) := by
    intro y i k; rw [duo_eq,v.gap _ i k]; unfold Gone D; omega
  have popE : pop (duo a c P t (t+1)) (a+c+2) (2*a+2)=pop P (a+c+2) (2*a+2) := by
    unfold duo; rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
  refine ⟨makeShelf s ((v.shut.after s _).after s _)
    (floorD s v.toFloor (by omega) (by omega) (by omega) (by omega)) al (b.enlarge (by omega))
    (.inl h) gap (by omega) l jr (by omega) (by rw [popE]; exact v.e),h,b,gap,l,jr,?_⟩
  intro k y i j; rw [duo_eq]; exact ⟨v.allE k y i j,by unfold Gone D; omega⟩

theorem Narrow.lastTwo (s : Size a c) (w : Strips a c) (v : Narrow a c t j P)
    (l : j=t+1 ∨ (j=t+2 ∧ j=a+c-1)) : Return a c I (cut a c P t) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  have tl := v.mn.1; have jr := v.j2; have e := v.evenT; have z := v.z; have h := v.side
  have ev := v.e
  obtain ⟨y,i,k,q⟩ := popPoint (show pop P (a+c+2) (2*a+2)≠0 by omega)
  obtain ⟨u,al,eh,ez⟩ := v.pair s (by omega) (by omega) v.mn.2.2.1 i k q
  apply solved q (by unfold D; omega)
  have gap : ∀ x, a+2≤x → x<a+c+1 → (duo a c P t y x ↔ t<x ∧ x≠j) := by
    intro x i' j'; rw [duo_eq,v.gap _ i' j']; unfold Gone D; omega
  rcases l with l|⟨l,k'⟩
  · apply firstGood s w
    refine ⟨u,by omega,by omega,?_⟩
    by_cases le : t+2<a+c+1
    · exact .inr ⟨al,t+2,⟨by omega,le,(gap _ (by omega) le).mpr (by omega),
        fun x i j p => by have := (gap x i (by omega)).mp p; omega⟩,by omega⟩
    exact .inl (pop0 (by intro x i j p; have := (gap x i j).mp p; omega))
  have b : Below a c (2*a) (duo a c P t y) := (v.b.after _).after _
  have size := v.gap.size tl v.j1 jr
  have ev' := u.even; rw [b.extend s] at ev'
  exact topGood s w ⟨⟨⟨u.toFloor,u.shut,b,u.n,u.o⟩,ev'⟩,al,by omega,
    ⟨by omega,by omega,(gap _ (by omega) (by omega)).mpr (by omega),
      fun x i j p => by have := (gap x i (by omega)).mp p; omega⟩,by omega⟩

theorem narrowGood (s : Size a c) (w : Strips a c) (v : Narrow a c t j P) : Good a c P := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  refine strategy (fun Q => ∃ i, Narrow a c i j Q) ?_ (v.zone.sz s) ⟨_,v⟩
  rintro Q ⟨t,u⟩
  refine ⟨safeN s u.toFloor u.n,?_⟩
  intro x p
  refine u.toShelf.answer s w p ?_ ?_
  · intro r; have := lessEdge s r p; have := u.side; omega
  intro eq; subst x
  have l := u.mn.1; have r := u.j2; have e := u.evenT; have g := u.j1
  by_cases k : t+2<j
  · exact reply ((u.gap (t+1) (by omega) (by omega)).mpr (by omega))
      (by unfold D; omega) ⟨_,u.recur s k⟩
  by_cases i : j=t+2 ∧ j<a+c-1
  · exact solved (u.al (j-a+1) (by omega)) (by unfold D; omega) (u.special s w i.1 i.2)
  exact u.lastTwo s w (by omega)

theorem narrowAt (s : Size a c) (w : Strips a c) (u : Shut a c P) (f : Floor a c P)
    (al : AllLow a c P) (b : Below a c (2*a) P) (h : edge a P=0)
    (g : Gap a c (a+3) j P) (r : a+3<j) (k : j<a+c+1)
    (e : pop P (a+c+2) (2*a)%2=1) (l : j≠a+c-1 → ∀ y, a+c+2≤y → y<2*a → P y) :
    Good a c P := by
  have := s.width; have := s.offset; have := s.odd
  exact narrowGood s w ⟨makeShelf s u f al (b.enlarge (by omega)) (.inl h) g
    (by omega) r k (by omega) (by rwa [b.extend s]),h,b,g,r,k,l⟩

theorem baseSupport (s : Size a c) (w : Strips a c) : BaseSupport a c := by
  have := s.width; have := s.offset
  constructor
  · intro P u d f q n o z; exact seven s w ⟨u,d,f,n,o,.inl ⟨q,z⟩⟩
  · intro P t u d m h n o z; exact eight s w ⟨u,d,m,h,n,o,z⟩
  · intro P u d t h n o z; exact emptyToe s w ⟨u,d,t,h,n,o,z⟩
  · intro P u d f q n o z; exact seven s w ⟨u,d,f,n,o,.inr ⟨q,z⟩⟩
  · intro P u f al b h t z e
    exact secondGood s w ⟨⟨rack s u f al b,e⟩,al,h,z,by omega,by omega⟩
  · intro P u f al b h _ z e
    exact secondGood s w ⟨⟨rack s u f al b,e⟩,al,h,z,by omega,by omega⟩
  intro P u f al b h k g e
  refine narrowAt s w u f al b h (j:=a+c-1) ?_ (by omega) (by omega) e (by omega)
  intro x i j
  by_cases l : a+3≤x
  · rw [g _ l j]; omega
  have r : x=a+2 := by omega
  subst x
  exact iff_of_false (fun q => by unfold toe at k; rw [bit1 q] at k; omega) (by omega)

#print axioms narrowGood
#print axioms baseSupport
end
end EdgeEnds
