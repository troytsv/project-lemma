import FanPassTwo
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
def Mirror (a c i : Nat) (P : Board) :=
  P (a-1) ∧ 4≤i ∧ i≤c-2 ∧ i%2=0 ∧ ground a c P%2=0 ∧ ¬P (c-2) ∧
  (∀ z, z<i → P z) ∧ aligned c P ∧
  (∀ z, a≤z → (P z ↔ a<z ∧ z<a+i ∨ z=2*a-1))

theorem reflectPair (s : Size a c) (h : Mirror a c i P) (q : P x)
    (l : 4≤x) (b : x<c-2) : ∃ y, cut a c P x y ∧ ∃ j, Mirror a c j (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.even
  obtain ⟨t,m,k,e,n,w,r,a0,v⟩ := h
  have pp : ∃ y, cut a c P x y ∧ 4≤y ∧ y<c-2 ∧
      ((x%2=0 ∧ y=x+1) ∨ (y%2=0 ∧ x=y+1)) := by
    by_cases g : x%2=0
    · exact ⟨x+1,survives ((a0 x l b g).mp q) (by omega) (by omega),
        by omega,by omega,.inl ⟨g,rfl⟩⟩
    have py : P (x-1) := (a0 (x-1) (by omega) (by omega) (by omega)).mpr
      (by rwa [show x-1+1=x by omega])
    exact ⟨x-1,survives py (by omega) (by omega),by omega,by omega,.inr (by omega)⟩
  obtain ⟨y,py,ly,by',f⟩ := pp
  have eq (z) (u : z<a) : duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y := by
    unfold duo cut D; rw [and_assoc];exact and_congr_right (fun _ => by omega)
  refine ⟨y,py,min i (min x y),(eq _ (by omega)).mpr ⟨t,by omega⟩,by omega,by omega,
    by omega,by have := grTwo q (by omega) py (by omega);omega,
    fun d => w d.1.1,fun z h => (eq _ (by omega)).mpr ⟨r _ (by omega),by omega⟩,?_,?_⟩
  · intro j l u p
    rw [eq _ (by omega),eq _ (by omega),a0 _ l u p]
    exact and_congr_right (fun _ => by omega)
  intro z h
  unfold duo cut
  rw [v _ h]
  unfold D;omega

theorem mirror (s : Size a c) (g : Legal a c P) (m : Mirror a c i P) : Lose a c P := by
  have := s.width; have := s.offset
  apply rule (I:=fun Q => ∃ i, Mirror a c i Q) g (by
    intro z p;by_cases e : a≤z
    · obtain ⟨_,_,b,_,_,_,_,_,d⟩ := m; have := (d _ e).mp p;omega
    omega) ⟨_,m⟩
  rintro Q u ⟨i,h⟩ ih
  have pairMove := fun {x} => reflectPair (x:=x) s h
  obtain ⟨t,l,k,e,n,w,r,_,b⟩ := h
  have z := r 0 (by omega); have o := r 1 (by omega);have d := r 2 (by omega)
  have lastB := (b (2*a-1) (by omega)).mpr (.inr rfl)
  have bb (v) (p : Q v) : v<a ∨ a<v ∧ v<a+i ∨ v=2*a-1 := by
    by_cases e : a≤v
    · exact .inr ((b _ e).mp p)
    exact .inl (by omega)
  have cl : low a i Q%2=1 := by
    unfold low
    rw [popAdd _ (j:=a+1) (by omega) (by omega),
      pop0 (r:=a+1) (by intro z _ _ p;have := bb _ p;omega),
      popfull (by intro z l m;exact (b _ (by omega)).mpr (.inl (by omega)))]
    omega
  refine ⟨fun f => f.2.elim (fun a => a z) (fun a => a.1.mp o d),?_⟩
  intro x q
  have h := u.1 _ q;unfold second hole at h
  have bx := bb _ q
  by_cases et : x=a-1
  · subst x
    apply (total (cutBound ..)).resolve_right
    have z0 : small a i (cut a c Q (a-1)) := by
      intro y p; have := bb _ p.1;have := p.2;unfold D at this;exact .inl (by omega)
    have q0 : split a c i (cut a c Q (a-1)) := by
      intro y p; have := bb _ p.1;have := p.2;unfold D at this;exact .inl (by omega)
    intro v
    have e := (bare s (step u _) (gone _ _ _ _) (by omega) q0).mp v
    unfold disjoint at e
    rw [vanish s z0] at e
    unfold low at *
    rw [cPop (by omega) (by omega)] at e;omega
  have tt := survives (a:=a) (c:=c) (x:=x) t (by omega) (by omega)
  have na : ¬Q a := fun p => by have := bb _ p;omega
  by_cases ex : x=0
  · subst x;exact Play.exit ⟨tt,.inl (gone _ _ _ _)⟩
  by_cases e1 : x=1
  · subst x
    exact Play.exit ⟨tt,.inr ⟨iff_of_false (gone _ _ _ _)
      (fun v => v (survives d (by omega) (by omega))),fun v => na v.1,
      fun v => v.2 (by unfold D;omega)⟩⟩
  have zz := survives (a:=a) (c:=c) (x:=x) z (by omega) (by omega)
  have oo := survives (a:=a) (c:=c) (x:=x) o (by omega) (by omega)
  by_cases b2 : x=2 ∨ x=2*a-1
  · obtain ⟨y,py,m⟩ : ∃ y, cut a c Q x y ∧
        ((x=2 ∧ y=2*a-1) ∨ (x=2*a-1 ∧ y=2)) := by
      rcases b2 with e|e
      · exact ⟨_,⟨lastB,by unfold D;omega⟩,.inl ⟨e,rfl⟩⟩
      exact ⟨_,survives d (by omega) (by omega),.inr ⟨e,rfl⟩⟩
    refine Play.pick py (single s (pair u _ _) (survives tt (by omega) (by omega))
      ?_ (survives zz (by omega) (by omega)) (survives oo (by omega) (by omega))
      ?_ ⟨⟨(b _ (by omega)).mpr (.inl (by omega)),by unfold D;omega⟩,by unfold D;omega⟩ ?_)
    · rintro v ⟨⟨p,dx⟩,dy⟩;have := bb _ p;unfold D at dx dy;omega
    · rintro ⟨⟨_,dx⟩,dy⟩;unfold D at dx dy;omega
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [grSame (by omega)];have := grDrop (a:=a) (c:=c) q (by omega);omega
    have := grDrop (a:=a) (c:=c) py (by omega)
    rw [grSame (x:=2*a-1) (by omega)] at this;omega
  by_cases eb : a≤x
  · apply Play.pick tt
    refine flat s (pair u _ _) (gone _ _ _ _) (i:=i) (by omega) ?_
      (by rw [grSame (by omega),grSame (by omega)];exact n) ?_
    · intro v p;have := bb _ p.1.1;have := p.2;unfold D at this;omega
    unfold low at *;rw [cPop (by omega) (by omega)]
    have := dPop (a:=a) (c:=c) (r:=a+i) (by omega) eb (by omega) q;omega
  by_cases mid : 4≤x ∧ x<c-2
  · obtain ⟨y,py,j,h⟩ := pairMove q mid.1 mid.2
    exact Play.pick py (ih x q y py ⟨j,h⟩)
  have ne : x≠c-2 := fun e => w (e ▸ q)
  have dd := survives (a:=a) (c:=c) (x:=x) d (by omega) (by omega)
  have nn := grDrop (a:=a) (c:=c) q (by omega)
  have yy : ∃ y, cut a c Q x y ∧ ((x=3 ∧ y=2*a-1) ∨ (x>c-2 ∧ y=a+2)) := by
    by_cases x3 : x=3
    · exact ⟨_,⟨lastB,by unfold D;omega⟩,.inl ⟨x3,rfl⟩⟩
    exact ⟨a+2,survives ((b _ (by omega)).mpr (.inl (by omega))) (by omega) (by omega),
      .inr ⟨by omega,rfl⟩⟩
  obtain ⟨y,v,j⟩ := yy
  refine Play.pick v (three s (pair u _ _) (survives tt (by omega) (by omega))
    (i:=i) (by omega) ?_ (survives zz (by omega) (by omega))
    (survives oo (by omega) (by omega)) (survives dd (by omega) (by omega))
    (fun f => na f.1.1) (by rw [grSame (by omega)];omega) ?_ ?_)
  · rintro z ⟨⟨p,dx⟩,dy⟩;have := bb _ p;unfold D at dx dy;omega
  · unfold low at *
    rcases j with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · rw [popAdd _ (j:=a+1) (by omega) (by omega),popAdd _ (l:=a+1) (j:=a+3) (by omega) (by omega),
        pop0 (r:=a+1) (by intro z _ _ p;have := bb _ p.1.1;omega),
        pop0 (l:=a+3) (by intro z _ _ p;have := p.1.2;unfold D at this;omega),
        popfull (by intro z _ _;exact ⟨⟨(b _ (by omega)).mpr (.inl (by omega)),
          by unfold D;omega⟩,by unfold D;omega⟩)]
      omega
    have h := dPop (a:=a) (c:=c) (l:=a) (r:=a+i) (by omega) (by omega) (by omega) v
    rw [cPop (x:=x) (by omega) (by omega)] at h;omega
  exact fun f => f.2.2 1 (by omega) ⟨⟨(b _ (by omega)).mpr (.inl (by omega)),by unfold D;omega⟩,
    by unfold D;omega⟩
theorem five (s : Size a c) (g : Legal a c P) (t : P (a-1)) (m : miss a c (c-2) P)
    (b : ∀ z, a≤z → (P z ↔ a<z ∧ z<a+(c-2) ∨ z=2*a-1)) : Lose a c P := by
  have := s.width; have := s.offset;have := s.even
  refine mirror s g (i:=c-2) ⟨t,by omega,by omega,by omega,grMiss s (by omega) m,
    fun h => (m _ (by omega)).mp h rfl,fun z l => (m _ (by omega)).mpr (by omega),?_,b⟩
  exact fun z _ _ _ => iff_of_true ((m _ (by omega)).mpr (by omega)) ((m _ (by omega)).mpr (by omega))
#print axioms five
end
end Rim.Fans
