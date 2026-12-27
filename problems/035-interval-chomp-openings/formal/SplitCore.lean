import SplitEven
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

def Swing (a c : Nat) (P : Board) (y v : Nat) :=
  ∃ x, P x ∧ y<x+a ∧ x+2*a<v+c ∧ M a c (cut a c P x)%2=1 ∧
    N a c (cut a c P x)%2=1 ∧ Z a c (cut a c P x)=0

theorem leftSwing (s : Shape a c P) (u : Least a c P y) (w : Last a c P v)
    (n : N a c P%2=1) (b : 2*a≤t) (e : t<3*a-c) (p : P t) (gt : y<t) :
    Swing a c P y v := by
  obtain ⟨l,h,g,k⟩ := u
  have := s.pos
  have := s.lt
  have := s.sep _ b e p _ w.1 w.2.1 w.2.2.1
  let x := y-a+1
  have d : a≤x := by unfold x; omega
  have f : x≤2*a-c := by unfold x; omega
  have eq : x+a=y+1 := by unfold x; omega
  have pk := s.lower t p x d f (by unfold D; omega)
  have m : M a c (cut a c P x)=1 := by
    refine popSingle l h ⟨g,by unfold D; omega⟩ ?_
    rintro z u v ⟨q,r⟩
    have : y≤z := Nat.le_of_not_gt fun i => k _ u i q
    unfold D at r; omega
  have nn := npreserve s d f (by
    intro z i j q; have := s.sep _ b e p _ i j q; omega)
  refine ⟨x,pk,by omega,by omega,by omega,by omega,pop0 ?_⟩
  rintro z i j ⟨q,r⟩
  have h0 := s.middle z q (by omega) (2*a) (by omega) (by omega)
  have : y≤2*a := Nat.le_of_not_gt fun i => k _ (by omega) i h0
  unfold D at r; omega

theorem singleM (s : Shape a c P) (u : Least a c P y)
    (g : ∀ t, 2*a≤t → t<3*a-c → P t → t≤y) :
    (∀ z, 3*a<z → ¬P z) ∧
    ∀ x, y<x+a → x≤2*a-c → M a c (cut a c P x)=1 := by
  have := s.pos
  have := s.lt
  obtain ⟨l,h,e,k⟩ := u
  constructor
  · intro z i p
    have := (s.bound p).2
    have h0 := s.middle z p (by omega) (2*a) (by omega) (by omega)
    have h1 := s.middle z p (by omega) (2*a+1) (by omega) (by omega)
    have : y≤2*a := Nat.le_of_not_gt fun j => k _ (by omega) j h0
    have := g _ (by omega) (by omega) h1
    omega
  intro x i j
  refine popSingle l h ⟨e,by unfold D; omega⟩ ?_
  intro t i j q
  exact Nat.le_antisymm (g _ i j q.1) (Nat.le_of_not_gt fun r => k _ i r q.1)

theorem swing (s : Shape a c P) (u : Least a c P y) (w : Last a c P v)
    (n : N a c P%2=1) (par : (L a c P+y+v+first a P)%2=1) :
    Swing a c P y v ∨ (first a P=1 ∧ Z a c P=0) := by
  by_cases hm : ∃ t, 2*a≤t ∧ t<3*a-c ∧ P t ∧ y<t
  · obtain ⟨t,l,h,p,d⟩ := hm
    exact .inl (leftSwing s u w n l h p d)
  have g := singleM s u (fun t l h p => Nat.le_of_not_gt fun f => hm ⟨t,l,h,p,f⟩)
  have z0 : Z a c P=0 := pop0 (fun _ i _ => g.1 _ i)
  have z1 (x) : Z a c (cut a c P x)=0 := pop0 (fun _ i _ p => g.1 _ i p.1)
  have := s.lt
  have := s.pos
  have := u.1
  have := s.upper w.1 w.2.1 w.2.2.1
  by_cases h : first a P=1
  · exact .inr ⟨h,z0⟩
  left
  have fd : first a P=0 := by unfold first at *; have := digit P (3*a); omega
  by_cases hn : ∃ t, 3*a-c+1≤t ∧ t<3*a ∧ P t ∧ t<v
  · obtain ⟨t,l,b,p,k⟩ := hn
    have := s.sep _ u.1 u.2.1 u.2.2.1 _ l b p
    let x := v+c-2*a-1
    have d : x≤2*a-c := by unfold x; omega
    have e : x+2*a+1=v+c := by unfold x; omega
    have i : y<x+a := by omega
    have := g.2 _ i d
    have nv : N a c (cut a c P x)=1 := by
      obtain ⟨r,h,p',f⟩ := w
      refine popSingle r h ⟨p',by unfold D; omega⟩ ?_
      rintro z i j ⟨q,k⟩
      have : z≤v := Nat.le_of_not_gt fun j' => f _ j' j q
      unfold D at k; omega
    exact ⟨x,s.lower t p x (by omega) d (by unfold D; omega),i,by omega,by omega,by omega,z1 _⟩
  obtain ⟨x,l,d,p⟩ := s.interior u w (by omega)
  have := g.2 _ l (by omega)
  have := npreserve s (x:=x) (by omega) (by omega) (by
    intro r i j q
    have : v≤r := Nat.le_of_not_gt fun h => hn ⟨r,i,j,q,h⟩
    omega)
  exact ⟨x,p,l,d,by omega,by omega,z1 _⟩

theorem swingExit (s : Shape a c P) (u : Least a c P y) (w : Last a c P v)
    (par : (L a c P+y+v+first a P)%2=1) (sw : Swing a c P y v) : exitTo a c P := by
  obtain ⟨x,p,d,e,m,n,z⟩ := sw
  have := u.1
  have := s.upper w.1 w.2.1 w.2.2.1
  have := ld s p (by omega) (by omega)
  obtain ⟨h1,h2,d⟩ := persist (x:=x) s (by omega) (by omega) (by omega) (by omega) y v u w
  exact ⟨x,p,.inr ⟨m,n,by omega,y,v,h1,h2,by omega⟩⟩

theorem nOddTall (s : Shape a c P) (m : M a c P%2=0) (n : N a c P%2=1)
    (tall : (first a P+Z a c P)%2≠0) : exitTo a c P := by
  have := s.pos
  have := s.lt
  have hh : M a c P≠0 := by
    intro h
    have := noT (Q:=P) (fun _ l _ => noTop s h _ l) s.lt
    omega
  obtain ⟨v,j⟩ := existsLast (show N a c P≠0 by omega)
  have p0 : P (2*a) := by
    apply Classical.byContradiction; intro r
    have := noT (Q:=P) (fun z l _ p => r (s.middle z p l _ (by omega) (by omega))) s.lt
    omega
  have u : Least a c P (2*a) := ⟨by omega,by omega,p0,by intro z i j; omega⟩
  have e : pop P (2*a+1) (3*a-c)≠0 := by
    intro e
    have h1 : M a c P=1 := by
      apply popSingle u.1 u.2.1 p0
      intro z i k p
      by_cases b : z=2*a
      · exact b
      have h := monoPop (l:=2*a+1) P (show z+1≤3*a-c by omega)
      rw [pop,ite_eq_left (show 2*a+1≤z by omega),bit1 p] at h
      omega
    omega
  obtain ⟨t,b,d,p,h⟩ := popMin e
  by_cases g : (L a c P+2*a+v+first a P)%2=1
  · exact swingExit s u j g (leftSwing s u j n (by omega) d p b)
  obtain ⟨dl,dm,dn⟩ := md s p (by omega) d
  have dq : first a (cut a c P t)=first a P := by
    unfold first bit cut; rw [and_iff_left (show ¬D a c t (3*a) by unfold D; omega)]
  have dz : Z a c (cut a c P t)=0 := by
    apply pop0
    rintro z i j ⟨q,r⟩
    have hp := s.middle z q (by omega) (z-a) (by omega) (by omega)
    have : t≤z-a := Nat.le_of_not_gt fun k => h _ (by omega) k hp
    unfold D at r; omega
  have := j.2.1
  have := j.1
  exact ⟨t,p,.inr ⟨by omega,by omega,by omega,2*a,v,u.survives (by unfold D; omega),
    j.survives (by unfold D; omega),by omega⟩⟩
end
end Gap
