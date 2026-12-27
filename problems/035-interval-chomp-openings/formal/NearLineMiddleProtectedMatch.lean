import NearLineMiddleProtectedW
import NearLineMiddleProtectedExtSpec
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

variable {f : Nat → Nat}

def Red (a c r : Nat) (P : Board) (x : Nat) :=
  r≤x ∧ x<c-2 ∧ P (a+x) ∧ x%2=1

structure Link (a c r : Nat) (P : Board) (f : Nat → Nat) : Prop where
  path : ∀ x, Red a c r P x → r≤f x ∧ f x<x ∧ f x%2=0 ∧ P (a+f x)
  inj : ∀ x y, Red a c r P x → Red a c r P y → f x=f y → x=y

def FreeB (a c r : Nat) (P : Board) (f : Nat → Nat) (x : Nat) :=
  ¬Red a c r P x ∧ ∀ y, Red a c r P y → f y≠x

theorem linkOf (m : EvenMate a c r P) : ∃ f, Link a c r P f := by
  obtain ⟨f,v⟩ := m
  refine ⟨f,?_,?_⟩
  · rintro x ⟨i,j,p,h⟩
    obtain ⟨l,r,o,q,_⟩ := v _ i j p h
    exact ⟨l,r,o,q⟩
  rintro x y ⟨i,j,p,h⟩ ⟨l,k,q,e⟩
  exact (v _ i j p h).2.2.2.2 _ l k q e

theorem Link.mate (v : Link a c r P f) : EvenMate a c r P := by
  refine ⟨f,?_⟩
  intro i l u p e
  have h : Red a c r P i := ⟨l,u,p,e⟩
  obtain ⟨a,b,c,d⟩ := v.path _ h
  exact ⟨a,b,c,d,fun j l k q g => v.inj i j h ⟨l,k,q,g⟩⟩

theorem Link.shrink (s : Size a c) (v : Link a c r P f) (e : SameB a i j P Q)
    (h : ∀ x, Red a c r P x → x≠i → x≠j → f x≠i ∧ f x≠j) : Link a c r Q f := by
  have := s.width
  have sub : ∀ x, Red a c r Q x → Red a c r P x ∧ x≠i ∧ x≠j := by
    rintro x ⟨l,u,p,o⟩
    obtain ⟨q,y,z⟩ := (e x (by omega)).mp p
    exact ⟨⟨l,u,q,o⟩,y,z⟩
  constructor
  · intro x t
    obtain ⟨r,h1,h2⟩ := sub x t
    obtain ⟨l,k,o,p⟩ := v.path x r
    exact ⟨l,k,o,(e _ (by have := t.2.1; omega)).mpr ⟨p,h x r h1 h2⟩⟩
  exact fun x y p q => v.inj _ _ (sub x p).1 (sub y q).1

theorem Link.remove (s : Size a c) (v : Link a c r P f) (p : Red a c r P i)
    (e : SameB a i (f i) P Q) : Link a c r Q f := by
  refine v.shrink s e ?_
  intro x t n _
  have := (v.path x t).2.2.1; have := p.2.2.2
  exact ⟨by omega,fun g => n (v.inj _ _ t p g)⟩

theorem Link.free (v : Link a c r P f) (l : c-2≤i) : FreeB a c r P f i :=
  ⟨fun h => by have := h.2.1; omega,fun y h => by have := h.2.1; have := (v.path _ h).2.1; omega⟩

theorem Link.spare (s : Size a c) (v : Link a c r P f)
    (odd : pop P (a+r) (2*a)%2=1) :
    ∃ x, r≤x ∧ x<a ∧ P (a+x) ∧ FreeB a c r P f x := by
  have := s.width; have := s.offset
  induction h : pop P (a+r) (2*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    by_cases none : ∃ i, Red a c r P i
    · obtain ⟨i,p⟩ := none
      obtain ⟨l,k,o,q⟩ := v.path i p
      obtain ⟨i1,i2,pi,io⟩ := p
      let Q := duo a c P (a+i) (a+f i)
      have sm : SameB a i (f i) P Q := by
        intro z j; unfold Q; rw [duoBefore (by omega) (by omega)]; simp
      have link := v.remove s ⟨i1,i2,pi,io⟩ sm
      have eq : pop Q (a+r) (2*a)+2=pop P (a+r) (2*a) :=
        duoCount pi q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
      obtain ⟨x,t,j,g,n,b⟩ := ih _ (by omega) link (by omega) rfl
      obtain ⟨px,ne,nf⟩ := (sm _ j).mp g
      refine ⟨_,t,j,px,?_,?_⟩
      · exact fun w => n ⟨t,w.2.1,g,w.2.2.2⟩
      intro y red e
      obtain ⟨a1,a2,p',yy⟩ := red
      exact b y ⟨a1,a2,(sm y (by omega)).mpr ⟨p',by intro h; subst y; omega,by omega⟩,yy⟩ e
    obtain ⟨z,l,k,p⟩ := popPoint (show pop P (a+r) (2*a)≠0 by omega)
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤z)
    exact ⟨x,by omega,by omega,p,fun m => none ⟨x,m⟩,fun y m => False.elim (none ⟨y,m⟩)⟩

theorem Link.other (s : Size a c) (v : Link a c r P f) (p : P (a+i)) (l : r≤i)
    (k : i<a) (h : FreeB a c r P f i) (ev : pop P (a+r) (2*a)%2=0) :
    ∃ j, r≤j ∧ j<a ∧ j≠i ∧ P (a+j) ∧ FreeB a c r P f j := by
  have := s.width
  let Q := cut a c P (a+i)
  have eq : pop Q (a+r) (2*a)+1=pop P (a+r) (2*a) := dPop (by omega) (by omega) (by omega) p
  have sm : SameB a i i P Q := by
    intro z t; unfold Q cut D; simp; omega
  have link := v.shrink s sm (fun x p _ _ => ⟨h.2 x p,h.2 x p⟩)
  obtain ⟨j,m,n,q,a',b'⟩ := link.spare s (by omega)
  obtain ⟨q',ne,_⟩ := (sm _ n).mp q
  refine ⟨j,m,n,ne,q',fun g => a' ⟨m,g.2.1,q,g.2.2.2⟩,?_⟩
  intro y r
  have ne' : y≠i := fun e => h.1 (e ▸ r)
  exact b' y ⟨r.1,r.2.1,(sm y (by have := r.2.1; omega)).mpr ⟨r.2.2.1,ne',ne'⟩,r.2.2.2⟩

#print axioms Link.other
end
end NearPass.Guarded
