import NearLineFansLoop
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

/-- Split the induction obligations from replies to the two middle entries,
the end flags, and the E row. -/
structure Steps (a c : Nat) : Prop where
  b : ∀ {P n x}, Line a c n P → a≤x → x<2*a → ¬goodAt a c off P x
  near : ∀ {P n t}, Line a c n P → t<c-2 → ¬goodAt a c off P (2*a+t)
  deep : ∀ {P n t}, Line a c n P → c-2≤t → t<a-3 → ¬goodAt a c off P (2*a+t)
  last : ∀ {P}, Line a c 31 P → ¬goodAt a c off P (3*a-1)
  lower : ∀ {P n t}, Line a c n P → 0<t → t<c-2 → ¬goodAt a c off P (3*a+t)
  upper : ∀ {P n t}, Line a c n P → c-1<t → t<2*c-3 → ¬goodAt a c off P (3*a+t)

theorem Line.next (h : Line a c n P) (s : Size a c) (q : Steps a c)
    (g : goodAt a c off P x) :
    ∃ y t, cut a c P x y ∧ Line a c t (duo a c P x y) := by
  have :=s.width;have :=s.offset
  have v:=g.1
  have w:=h.top _ v
  by_cases ax : x<a
  · exact False.elim (h.guard s ax g)
  by_cases bx : x<2*a
  · exact False.elim (q.b h (by omega) bx g)
  by_cases cx : x<3*a-3
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤x by omega)
    by_cases k : i<c-2
    · exact False.elim (q.near h k g)
    exact False.elim (q.deep h (by omega) (by omega) g)
  by_cases ex : 4*a≤x
  · obtain ⟨y,l,u,p,ne⟩:=popOther ex (by omega) v h.even
    exact ⟨y,n,survives p ne (by omega),h.carry s v p ne.symm ex l⟩
  suffices ∃ y z t, P y ∧ P z ∧ y<z ∧ z<y+a ∧ (x=y ∨ x=z) ∧
       Line a c t (duo a c P y z) by
    obtain ⟨y,z,t,py,pz,lt,hi,hx,st⟩:=this
    rcases hx with rfl|rfl
    · exact ⟨_,_,survives pz (by omega) hi,st⟩
    have eq : duo a c P y x=duo a c P x y := by
      funext u;apply propext
      exact ⟨fun r=>⟨⟨r.1.1,r.2⟩,r.1.2⟩,fun r=>⟨⟨r.1.1,r.2⟩,r.1.2⟩⟩
    rw [eq] at st
    exact ⟨_,_,survives py (by omega) (by omega),st⟩
  by_cases dx:3*a<x
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases l : i<c-2
    · exact False.elim (q.lower h (by omega) l g)
    by_cases u : c-1<i
    · exact False.elim (q.upper h u (by omega) g)
    have b:P (3*a+(c-2)) := by
      by_cases j:i=c-2
      · exact j ▸ v
      exact h.lock.mpr ((show i=c-1 by omega) ▸ v)
    exact ⟨_,_,_,b,h.lock.mp b,by omega,by omega,by omega,h.matchPair s⟩
  have e:=(h.edge _ (by omega) (by omega)).mp v
  unfold tag at e
  obtain ⟨Z,Y,X,O⟩:=h.last s
  rcases h.flag with rfl|rfl|rfl|rfl|rfl
  · omega
  · exact ⟨_,_,16,Z.mpr (by omega),Y.mpr (by omega),by omega,by omega,by omega,
      h.matchEnd s (by omega)⟩
  · exact ⟨_,_,16,Y.mpr (by omega),X.mpr (by omega),by omega,by omega,by omega,
      h.matchEnd s (by omega)⟩
  · exact ⟨_,_,16,X.mpr (by omega),O.mpr (by omega),by omega,by omega,by omega,
      h.matchEnd s (by omega)⟩
  · by_cases o:x=3*a
    · exact ⟨_,_,22,Z.mpr (by omega),O.mpr (by omega),by omega,by omega,by omega,
        h.matchEnd s (by omega)⟩
    by_cases b:x=3*a-1
    · subst x;exact False.elim (q.last h g)
    exact ⟨_,_,28,Z.mpr (by omega),Y.mpr (by omega),by omega,by omega,by omega,
      h.matchEnd s (by omega)⟩

theorem Line.play (s : Size a c) (q : Steps a c) (h : Line a c n P) : Loss a c off P := by
  have :=s.width;have :=s.offset
  induction w : count P (5*a) using Nat.strongRecOn generalizing P n with
  | ind j ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,g⟩
    obtain ⟨y,t,b,v⟩:=h.next s q g
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) g.1
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by have :=h.top _ g.1;omega)
    exact (recursion.mp g.2).2 ⟨y,b,ih _ (w ▸ dec) v rfl⟩

#print axioms Line.play

end
end NearPass.Fans
