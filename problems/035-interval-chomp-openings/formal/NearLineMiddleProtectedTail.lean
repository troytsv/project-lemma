import NearLineMiddleProtectedPrefix
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

variable {f : Nat → Nat}

theorem swapMate (s : Size a c) (u : Link a c r P f) (ev : r%2=0)
    (l : r≤i) (e : (i=r+1 ∧ j=r) ∨ (i≠r+1 ∧ j=r+1))
    (p : P (a+r)) (q : P (a+(r+1))) (k : r+1<c-2)
    (b : SameB a i j P Q) : EvenMate a c r Q := by
  have := s.width
  have z : Red a c r P (r+1) := ⟨by omega,k,q,by omega⟩
  have rr : f (r+1)=r := by
    obtain ⟨h,g,_,_⟩ := u.path _ z; omega
  have sub : ∀ y, Red a c r Q y → Red a c r P y ∧ y≠i ∧ y≠j ∧ f y≠r := by
    rintro y ⟨l,t,m,t'⟩
    obtain ⟨w,a',b'⟩ := (b _ (by omega)).mp m
    have d : Red a c r P y := ⟨l,t,w,t'⟩
    exact ⟨d,a',b',fun g => by have := u.inj _ _ d z (g.trans rr.symm); omega⟩
  let g := fun x => if f x=i then r else f x
  suffices Link a c r Q g from this.mate
  constructor
  · intro x h
    obtain ⟨d,k,h',m⟩ := sub _ h
    obtain ⟨l',b',o',t⟩ := u.path x d
    have := d.2.1
    unfold g; split
    · exact ⟨by omega,by omega,ev,(b _ (by omega)).mpr ⟨p,by omega⟩⟩
    exact ⟨l',b',o',(b _ (by omega)).mpr ⟨t,by omega⟩⟩
  intro x y a b e'
  obtain ⟨dx,_,_,mx⟩ := sub _ a
  obtain ⟨dy,_,_,my⟩ := sub _ b
  apply u.inj _ _ dx dy
  unfold g at e'; split at e' <;> split at e' <;> omega

theorem E.tail (s : Size a c) (u : E a c r P) (l : r≤i) (m : i<a) (p : P (a+i))
    (ex : ∃ y, r<y ∧ P (2*a+y)) (k : i<c-2 ∨ ¬P (2*a-1)) :
    Answer a c (EvenState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset
  obtain ⟨y,t,q⟩ := ex
  have := u.bound _ q
  have p0 := u.toCore.force s q (j:=r) (by omega)
  have p1 := u.toCore.force s q (j:=r+1) (by omega)
  have pick : ∃ j, P (a+j) ∧ ((i=r+1 ∧ j=r) ∨ (i≠r+1 ∧ j=r+1)) := by
    by_cases g : i=r+1
    · exact ⟨_,p0,.inl ⟨g,rfl⟩⟩
    exact ⟨_,p1,.inr ⟨g,rfl⟩⟩
  obtain ⟨j,t',g⟩ := pick
  refine extendB s u p t' m (by omega) (by omega) l (by omega) ?_ (.inr ?_) ?_
  · exact k.elim (fun h => .inl ⟨h,by omega⟩) (fun v => .inr (.inr (.inr v)))
  · intro z h p
    have ne : z≠2*a+r := fun e => u.absent (e ▸ p)
    omega
  obtain ⟨f,v⟩ := linkOf u.mate
  exact fun _ b => swapMate s v u.even l g p0 p1 (by omega) b

theorem E.high (s : Size a c) (u : E a c r P) (l : c-2≤i) (m : i<a) (p : P (a+i))
    (w : P (2*a-1)) : Answer a c (EvenState a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.le
  obtain ⟨y,g,q,_⟩ := u.guard w
  have ex : ∃ j, c-2≤j ∧ j<a ∧ j≠i ∧ P (a+j) ∧ (i=a-1 ∨ j=a-1) := by
    by_cases e : i=a-1
    · rw [Nat.add_assoc] at q
      exact ⟨_,by unfold k; omega,by unfold k; omega,by unfold k; omega,q,.inl e⟩
    exact ⟨a-1,by omega,by omega,by omega,by rwa [show a+(a-1)=2*a-1 by omega],.inr rfl⟩
  obtain ⟨j,d,n,v,b,t⟩ := ex
  refine extendB s u p b m n v.symm (by omega) (by omega) (by omega) (.inl ?_) ?_
  · intro z _ p; have := u.bound _ p; omega
  intro Q same
  exact extendMate s u (fun z l k => (same z (by omega)).trans (and_iff_left (by omega)))
    (by intros; omega) u.even (Nat.le_refl _)

#print axioms E.tail
#print axioms E.high
end
end NearPass.Guarded
