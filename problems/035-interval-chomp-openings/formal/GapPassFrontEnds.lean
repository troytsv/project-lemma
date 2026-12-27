import GapPassFrontCloud
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


theorem noHead (s : Bounds a c k n) (h : Link a c k n i j P)
    (q : ∀ m, m<k+n → m≠j → P (3*a+m))
    (hs : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (right : pop P (4*a+k+1) (5*a+1)%2=1)
    (ne : ¬P (4*a)) (ne' : ¬P (3*a+k+n)) :
    ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  have top (z) (p : P z) : z<4*a+k+n := by
    by_cases e : z<4*a+k+n
    · exact e
    have :=h.cap z p
    exact False.elim (ne' (Islands.down s h.f p (by omega) (by unfold D;omega)))
  have no : ¬P (5*a) := fun b=>by have :=top _ b;omega
  rw [grow _ (by omega),bit0 no,Nat.add_zero] at right
  obtain ⟨z,d,m,w⟩:=popPoint (show pop P (4*a+k+1) (5*a)≠0 by omega)
  have :=h.cap z w
  rintro ⟨p,b⟩
  apply (recursion.mp b).2
  refine ⟨z,⟨w,by unfold D;omega⟩,Screen.DuoPass.FifthHigh.paired s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨q 0 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    (fun b=>b.1.2 (.inl rfl))
    (fun m l u=>⟨⟨q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)
    ?_ (oneAbove (by omega) (by omega) p (by omega) hs c) ?_
    (iff_of_false (fun b=>ne b.1.1) (fun b=>ne' (by rw [Nat.add_assoc];exact b.1.1)))
    (fun b=>by have :=top _ b.1.1;omega)⟩
  · intro y b l;have :=h.cap _ b.1.1;have :=top _ b.1.1;have :=b.1.2;unfold D at this;omega
  have :=popDrop (Q:=duo a c P (3*a+1) z) d m w (by
    intro y l u;exact ⟨fun b=>⟨b.1.1,by have :=b.2;unfold D at this;omega⟩,fun b=>by
      have :=h.cap _ b.1;exact ⟨⟨b.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
  unfold duo at this;omega

theorem Cloud.ends (s : Bounds a c k n) (h : Cloud a c k n i j P) (tip : P (5*a))
    (x) (p : P x) (l : 4*a-1≤x) (u : x≤4*a)
    (d : pop (cut a c P x) (4*a+k+1) (5*a+1)%2=1) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  have y' : x=4*a-1 := by
    by_cases r : x=4*a
    · subst x
      have w :=popDrop (Q:=cut a c P (4*a)) (by omega : 4*a+k+1≤5*a) (by omega : 5*a<5*a+1)
        tip (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
      have :=h.right;omega
    omega
  subst x
  have a₀ : P (4*a) := h.same.mpr (by rwa [show 3*a+k+n=4*a-1 by omega])
  let R:=duo a c P (4*a-1) (4*a)
  have ne : ¬R (4*a) := fun b=>b.2 (.inl rfl)
  have ne' : ¬R (3*a+k+n) := fun b=>b.1.2 (.inl (by omega))
  have w : cut a c P (4*a-1) (4*a) := ⟨a₀,by unfold D;omega⟩
  have link : Link a c k n i j R :=
    ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),h.l,h.o,h.g,h.u,
      ⟨⟨h.low,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>h.gap p.1.1,fun _ t=>h.cap _ t.1.1⟩
  have full (m) (l:m<k+n) (u:m≠j) : R (3*a+m) :=
    ⟨⟨h.q m l u,by unfold D;omega⟩,by unfold D;omega⟩
  have hs : pop (CrestPass.hole a R) 1 (a+1)%2=1 := by
    unfold R duo
    rw [←toggle (by omega) (by omega) w c,←toggle (by omega) (by omega) p c];have :=h.hs;omega
  have right : pop R (4*a+k+1) (5*a+1)%2=1 := by
    rw [popEq (Q:=cut a c P (4*a-1))]
    · exact d
    intro z l u;exact and_iff_left_of_imp (fun p=>by have :=p.2;unfold D at this;unfold D;omega)
  have left : pop R (4*a+2) (4*a+n+1)%2=1 := by
    rw [popEq (Q:=P) (by intro z l u;exact ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact h.left
  have k' : Cloud a c k n i j R :=
    ⟨link,full,iff_of_false ne ne',hs,left,right,noHead s link full hs right ne ne'⟩
  refine fun b=>(recursion.mp b.2).2 ⟨_,w,k'.loss s ?_⟩
  intro z d l u
  have :=d.1.2;have r:=d.2
  unfold D at this r;omega

#print axioms Cloud.ends
end Solo
end
end Screen.Coast.GapPass
