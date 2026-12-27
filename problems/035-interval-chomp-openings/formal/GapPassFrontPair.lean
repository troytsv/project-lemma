import GapPassFrontSolo
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem Single.step (s : Bounds a c k n) (h : Single a c k n i t P) (p : P x)
    (l : 3*a+i<x) (u : x≤4*a) (v : x<3*a+t ∨ 3*a+k+t<x) :
    ∃ y, cut a c P x y ∧ Single a c k n i t (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  let W:=cut a c P x
  have ws:=toggle (by omega) u p c
  have hs:=h.hs
  have f : Room a c (3*a) W :=
    ⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
  have q : W (4*a+i) := ⟨h.low,by unfold D;omega⟩
  have b : W (4*a+k+t) := ⟨h.high,by unfold D;omega⟩
  obtain ⟨y,r,d,w,z,g,j⟩ : ∃ y, W y ∧ 3*a+i<y ∧ y≤4*a ∧ (y<3*a+t ∨ 3*a+k+t<y) ∧
      (t<n → (duo a c P x y (4*a) ↔ duo a c P x y (3*a+k+n))) ∧
      (¬duo a c P x y (3*a+i+1) ∨ 3*a+k+t<x ∧ 3*a+k+t<y) := by
    by_cases a' : t<n ∧ 3*a+k+n≤x
    · obtain ⟨y,r,v,d⟩ : ∃ y, P y ∧ 3*a+k+n≤y ∧ y≤4*a ∧ x≠y := by
        by_cases e : x=4*a
        · subst x; exact ⟨_,(h.same a'.1).mp p,by omega⟩
        exact ⟨_,(h.same a'.1).mpr (by rwa [show 3*a+k+n=x by omega]),by omega⟩
      refine ⟨y,⟨r,by unfold D;omega⟩,by omega,by omega,by omega,?_,.inr (by omega)⟩
      intro _
      apply iff_of_false <;> intro b <;> have :=b.1.2 <;> have g:=b.2 <;> unfold D at this g <;> omega
    have same : t<n → (W (4*a) ↔ W (3*a+k+n)) := by
      intro r;unfold W cut D;rw [h.same r];exact and_congr_right fun _=>by omega
    obtain ⟨m,hm,c'⟩ : ∃ m, loose k n i t m ∧ W (3*a+m) ∧
        (i+1<t → W (3*a+(i+1)) → m=i+1) := by
      by_cases d : i+1<t ∧ W (3*a+(i+1))
      · exact ⟨_,by unfold loose;omega,d.2,by intros;rfl⟩
      obtain ⟨m,r,q'⟩:=spare s f h.l h.o h.g h.u q b
        (by unfold W;omega) same
      exact ⟨m,r,q',fun e f=>False.elim (d ⟨e,f⟩)⟩
    unfold loose at hm
    refine ⟨_,c'.1,by omega,by omega,by omega,?_,?_⟩
    · intro r;change cut a c W _ _ ↔ cut a c W _ _
      unfold cut D;rw [same r];exact and_congr_right fun _=>by omega
    by_cases z : i+1<t
    · left;intro w
      have q':=c'.2 z (by rw [←Nat.add_assoc];exact w.1)
      have :=w.2;unfold D at this;omega
    exact .inr (by omega)
  let R:=duo a c P x y
  have u':=toggle (by omega) w r c
  refine ⟨y,r,⟨CrestPass.kept s.toSize h.f (by omega) (by omega),h.l,h.o,h.g,h.u,
    ⟨q,by unfold D;omega⟩,⟨b,by unfold D;omega⟩,fun z p=>h.cap z p.1.1,?_,
    by unfold duo;unfold W at u';omega,g⟩⟩
  rcases j with j|j
  · have first : R (4*a+i):=⟨q,by unfold D;omega⟩
    rw [popSingle (by omega) (by omega) first]
    intro z l' u' p'
    have :=h.cap z p'.1.1
    by_cases d : z=4*a+i
    · exact d
    have f' : Room a c (3*a) R := CrestPass.kept s.toSize h.f (by omega) (by omega)
    exact False.elim (j (Islands.down s f' p' (by omega) (by unfold D;omega)))
  have eq : pop R (4*a+2) (4*a+n+1)=pop P (4*a+2) (4*a+n+1) :=
    popEq (Q:=P) (by intro z l u;exact ⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩)
  rw [eq];exact h.odd

#print axioms Single.step
end Solo
end
end Screen.Coast.GapPass
