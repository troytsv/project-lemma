import SplitMoves
namespace Gap
open Interval
noncomputable section
variable {a c x y v w t j b : Nat} {P Q : Board}

def exitTo (a c : Nat) (P : Board) := ∃ x, P x ∧ test a c (cut a c P x)

theorem noTop (s : Shape a c P) (h : M a c P=0) :
    ∀ z, 3*a≤z → ¬P z := by
  have := s.lt
  intro z d p
  have b := s.middle z p d (2*a) (by omega) (by omega)
  have e := monoPop (l:=2*a) P (show 2*a+1≤3*a-c by omega)
  rw [pop,ite_eq_left (Nat.le_refl _),bit1 b] at e
  unfold M at h; omega

theorem noT {Q : Board} (h : ∀ z, 3*a≤z → z<4*a-c → ¬Q z) (g : c<a) :
    first a Q=0 ∧ Z a c Q=0 :=
  ⟨bit0 (h _ (by omega) (by omega)),pop0 (fun _ l u => h _ (by omega) u)⟩

theorem leastClears (s : Shape a c P) (h : Least a c P y) :
    first a (cut a c P y)=0 ∧ Z a c (cut a c P y)=0 := by
  have := s.lt
  obtain ⟨l,k,_,g⟩ := h
  apply noT _ s.lt
  rintro z d e ⟨p,hz⟩
  have : y=2*a := by
    have u := s.middle z p d (2*a) (by omega) (by omega)
    exact Nat.le_antisymm (Nat.le_of_not_gt fun f => g _ (by omega) f u) l
  unfold D at hz; omega

theorem rightClears (s : Shape a c P) (h : Last a c P v) :
    let b := v+c-2*a
    a≤b ∧ b≤2*a-c ∧ P b ∧ M a c (cut a c P b)=M a c P ∧
    N a c (cut a c P b)=0 ∧ first a (cut a c P b)=first a P ∧
    Z a c (cut a c P b)=Z a c P := by
  obtain ⟨d,e,f,g⟩ := h
  have := s.lt
  have := s.pos
  have := s.upper d e f
  have kt : ∀ z, 3*a≤z → z<4*a-c → P z → ¬D a c (v+c-2*a) z := by
    intro z l u p
    have w := s.middle z p l (z-a) (by omega) (by omega)
    have := s.sep (z-a) (by omega) (by omega) w v d e f
    unfold D; omega
  dsimp
  refine ⟨by omega,by omega,s.lower _ f _ (by omega) (by omega) (by unfold D; omega),
     mpreserve s (by omega) (by omega) ?_,pop0 ?_,?_,popEq ?_⟩
  · intro t i j p; have := s.sep _ i j p _ d e f; omega
  · rintro t i j ⟨p,r⟩
    have : t≤v := Nat.le_of_not_gt fun w => g _ w j p
    unfold D at r; omega
  · unfold first bit
    have e0 : cut a c P (v+c-2*a) (3*a) ↔ P (3*a) :=
      ⟨fun h => h.1,fun p => ⟨p,kt _ (by omega) (by omega) p⟩⟩
    rw [propext e0]
  · intro t i j; exact ⟨fun h => h.1,fun p => ⟨p,kt t (by omega) j p⟩⟩

theorem nEven (s : Shape a c P) (n : N a c P%2=0) (notE : ¬Even a c P) :
    exitTo a c P := by
  have := s.pos
  have := s.lt
  by_cases ll : L a c P%2=0
  · by_cases mm : M a c P%2=0
    · have t : (first a P+Z a c P)%2≠0 := fun k => notE ⟨ll,mm,n,k⟩
      obtain ⟨x,l,h,p⟩ : ∃ x, 3*a≤x ∧ x<4*a-c ∧ P x := by
        by_cases e : P (3*a)
        · exact ⟨3*a,by omega,by omega,e⟩
        have : first a P=0 := bit0 e
        obtain ⟨x,j,k,p⟩ := popPoint (show pop P (3*a+1) (4*a-c)≠0 from
          (show Z a c P≠0 by omega))
        exact ⟨x,by omega,k,p⟩
      have := td s p l h
      exact ⟨x,p,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
    obtain ⟨y,w⟩ := existsLeast (show M a c P≠0 by omega)
    have := md s w.2.2.1 w.1 w.2.1
    have := leastClears s w
    exact ⟨y,w.2.2.1,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
  by_cases mm : M a c P=0
  · have ht := noTop s mm
    by_cases nn : N a c P=0
    · obtain ⟨x,l,h,p⟩ := popPoint (P:=P) (l:=a) (r:=2*a-c+1) (by unfold L at ll; omega)
      have := ld s p l (by omega)
      have em : M a c (cut a c P x) = 0 := by
        -- Monotonicity under deleting points.
        apply Classical.byContradiction; intro u
        obtain ⟨y,v,w,q,_⟩ := popPoint u
        have r := monoPop (l:=2*a) P (show y+1≤3*a-c by omega)
        rw [pop,ite_eq_left v,bit1 q] at r
        unfold M at mm; omega
      have en : N a c (cut a c P x)=0 := by
        apply Classical.byContradiction; intro u
        obtain ⟨y,v,w,q,_⟩ := popPoint u
        have r := monoPop (l:=3*a-c+1) P (show y+1≤3*a by omega)
        rw [pop,ite_eq_left v,bit1 q] at r
        unfold N at nn; omega
      have := noT (Q:=cut a c P x) (fun t l _ w => ht t l w.1) s.lt
      exact ⟨x,p,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
    obtain ⟨v,h⟩ := existsLast nn
    obtain ⟨b,d,f,i,j,k,l⟩ := rightClears s h
    have := ld s f b d
    have := noT (Q:=P) (fun t l _ => ht t l) s.lt
    exact ⟨v+c-2*a,f,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
  obtain ⟨t,l,h,p⟩ := popPoint mm
  have pa := s.lower t p a (by omega) (by omega) (by unfold D; omega)
  have := ld s pa (by omega) (by omega)
  have wm : M a c (cut a c P a)=0 := by
    apply pop0; rintro z u v ⟨_,i⟩; unfold D at i; omega
  have := npreserve (x:=a) s (by omega) (by omega) (by intro z u v _; omega)
  have := noT (Q:=cut a c P a) (c:=c)
    (by rintro z u _ ⟨_,i⟩; unfold D at i; omega) s.lt
  exact ⟨a,pa,.inl ⟨by omega,by omega,by omega,by omega⟩⟩

theorem nOddFlat (s : Shape a c P) (m : M a c P%2=0) (n : N a c P%2=1)
    (flat : (first a P+Z a c P)%2=0) : exitTo a c P := by
  obtain ⟨v,k⟩ := existsLast (show N a c P≠0 by omega)
  by_cases q : L a c P%2=0
  · have := nd s k.2.2.1 k.1 k.2.1
    exact ⟨v,k.2.2.1,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
  obtain ⟨b,d,f,i,j,u,l⟩ := rightClears s k
  have := ld s f b d
  exact ⟨v+c-2*a,f,.inl ⟨by omega,by omega,by omega,by omega⟩⟩
end
end Gap
