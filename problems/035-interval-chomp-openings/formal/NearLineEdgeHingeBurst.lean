import NearLineEdgeHingeFamily
import NearLineMiddleProtectedHingeBurst
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000



theorem after (s : Size a c) (f : Split a c r P) (n : Neutral a c P)
    (l : 2≤t) (v : t<r) (_o : t%2=0) (cnt : far a c (cut a c P (a+t))%2=0)
    (top : ¬P (3*a-1) ∨ ∀ i,i<c-2 → P (a+i))
    (w : (x=a+(t-1) ∧ h=t-1) ∨ (x=3*a+(t-1) ∧ h=t)) :
    Packet a c h r (duo a c P (a+t) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top
  let Q :=duo a c P (a+t) x
  have stock : Stock a c r P := ⟨f.pos,by omega,f.odd,f.row _ (by omega),f.bp,f.center,f.high⟩
  have light : Light a c r P := by
    refine ⟨n,by omega,?_⟩
    intro p z j u
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact top.resolve_left (fun t=>t p) _ (by omega)
  have g : ∀ z, 2*a+k a c≤z → z<3*a → (Q z ↔ cut a c P (a+t) z) := by
    intro z j u
    exact ⟨And.left,fun y=>⟨y,by have := y.2;unfold D at *;omega⟩⟩
  have frame : Frame a c Q := duoFrame f.toFrame (by omega) (by omega)
  refine ⟨frame,stock.same s (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
    neutralCopy s stock.stop light (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)) (fun _ p=>p.1.1),
    ?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.row _ (by omega))
  · intro i b;rw [duoEq];unfold D
    exact ⟨by omega,fun h=>⟨f.cols _ (by omega),by omega⟩⟩
  · intro i b p j d u
    by_cases m : j≤i
    · exact m
    exact False.elim (u (Hall.forced s frame p (by omega) (by omega) (by omega) (by omega)))
  · unfold far;rw [popEq g];exact cnt
  · intro z p;have := p.1.2;have := p.2;unfold D at *;omega
  intro i b p;have := p.1.2;unfold D at this;omega

theorem burst (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (tl : TwoRowsLaw a c) (op : OddPuncture a c) (pl : ProtectedLaw a c) (ol : OriginLaw a c) :
    FinalBurstLaw a c := by
  intro P r t f n l v o cnt top attack
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.top;have :=f.odd
  have bf : ∀ z,a≤z → z<a+r → P z := by
    intro z h u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h; exact f.row _ (by omega)
  have w : pairs P (3*a) (3*a+t) := f.strip.sub (by omega) (by omega) rfl
  by_cases g : P (3*a+(t-1))

  · have u := after (x:=3*a+(t-1)) (h:=t) s f n l v o cnt top (.inr ⟨rfl,rfl⟩)
    have b : ¬duo a c P (a+t) (3*a+(t-1)) (a+t) := fun p=>p.1.2 (.inl rfl)
    refine (recursion.mp attack.2).2 ⟨3*a+(t-1),⟨g,by unfold D;omega⟩,family s ll hl hh tl op pl ol (.inr ⟨_,_,_,
      (u.two (y:=t) l (by omega) v o o b b ?_
       ⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩ ?_ ?_ (fun _ => ⟨?_,fun p=>p.2 (.inl rfl)⟩))⟩)⟩
    · intro z j l q
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
      rw [Nat.add_assoc];exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
    · intro z j l q
      exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (bf _ (by omega) (by omega))) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        (bf _ (by omega) (by omega)))
    · exact (w.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (by
        intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega))
    have h := w (3*a+(t-2)) (by omega) (by omega) (by omega)
    rw [show 3*a+(t-2)+1=3*a+(t-1) by omega] at h
    exact ⟨⟨h.mpr g,by unfold D;omega⟩,by unfold D;omega⟩
  have d : Domino P (3*a) (3*a+(t-1)) := by
    have m := w (3*a+(t-2)) (by omega) (by omega) (by omega)
    rw [show 3*a+(t-2)+1=3*a+(t-1) by omega] at m
    exact ⟨3*a+(t-2),by omega,by omega,by omega,w.sub (by omega) (by omega) rfl,fun p=>g (m.mp p),by intro i j k;omega⟩
  have u := after (x:=a+(t-1)) (h:=t-1) s f n l v o cnt top (.inl ⟨rfl,rfl⟩)
  refine (recursion.mp attack.2).2 ⟨a+(t-1),survives (bf _ (by omega) (by omega)) (by omega) (by omega),
    family s ll hl hh tl op pl ol (.inl ⟨_,_,(u.one (by omega) (by omega) (by omega) ?_ (d.copy (by omega) ?_))⟩)⟩
  · intro z j l q
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),
      and_iff_right (bf _ (by omega) (by omega)),and_iff_right (bf _ (by omega) (by omega))]
    omega
  intro z j l;rw [duoEq];exact and_iff_left (by unfold D;omega)


#print axioms burst
end
end NearPass.Hinge.Parcel
