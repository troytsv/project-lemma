import GapPassFilmDawn
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable (s:Bounds a c k n) (p:Deck a c k n j P)
include s p
theorem Deck.neutral (l:n<t) (u:t<k+n)
    (o:ys a k (cut a c P (3*a+t))%2=1) :
    ∃ i,2≤i ∧ i<k+n ∧ (j=2 ∨ i=2) ∧ cut a c P (3*a+t) (3*a+i) ∧
      ys a k (duo a c P (3*a+t) (3*a+i))%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have big : k+4<t:=by
    have h:=o;unfold ys at h
    obtain ⟨z,l',r,v⟩:=popPoint (show pop (cut a c P (3*a+t)) (4*a+k+1) (5*a)≠0 by omega)
    have :=p.cap _ v.1;unfold cut D at v;omega
  let R:=cut a c P (3*a+t)
  have high (z) (h:R z) (v:4*a+k<z) : 4*a+k+4<z ∧ z<5*a-1:=by
    have :=p.cap _ h.1;unfold R cut D at h;omega
  by_cases q:j=2
  case neg =>
    refine ⟨2,by omega,by omega,.inr rfl,⟨(p.q23 (by omega)).1,by unfold D;omega⟩,?_⟩
    unfold ys
    rw [popEq (Q:=R) (by
      intro z l u;exact ⟨fun g=>g.1,fun h=>⟨h,by have :=high _ h (by omega);unfold D;omega⟩⟩)]
    exact o
  let W:=duo a c R (3*a+(k+n)) (4*a)
  have f:Room a c (3*a) R:=⟨p.f.toReady.keep s.toSize (by omega),
    fun z l u=>⟨p.f.haveAt _ l u,by unfold D;omega⟩⟩
  have hh: R (3*a+(k+n)):=⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩
  have a0:cut a c R (3*a+(k+n)) (4*a):=⟨⟨by
    rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have eq (z) (l:4*a+k+1≤z) (e:z<5*a) : W z ↔ R z:=by
    refine ⟨fun g=>g.1.1,fun h=>?_⟩
    have :=high _ h (by omega)
    exact ⟨⟨h,by unfold D;omega⟩,by unfold D;omega⟩
  have rail:Rail a c k W:=by
    refine ⟨CrestPass.kept s.toSize f (by omega) (by omega),?_,?_,?_,?_⟩
    · exact ⟨⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
    · exact ⟨⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
    · exact ⟨⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩
    intro z g v
    have :=p.cap _ g.1.1.1;unfold W R duo cut D at g;omega
  have debt:hs a W%2=0:=by
    unfold hs W duo
    rw [←Narrow.toggle (by omega) (by omega) a0 c,
        ←Narrow.toggle (by omega) (by omega) hh c]
    unfold R
    rw [←Narrow.toggle (by omega) (by omega) (p.upper t l (by omega)) c]
    have :=p.d;unfold hs at this;omega
  have odd:ys a k W%2=1:=by unfold ys;rw [popEq eq];exact o
  obtain ⟨i,h,v,y⟩:=FifthHigh.neutral s rail debt odd (fun h=>p.gap (q.symm ▸ h.1.1.1))
  have ne:i≠k+n:=by rintro rfl;exact h.1.2 (.inl rfl)
  unfold Active at v
  refine ⟨i,by omega,by omega,.inl q,h.1.1,?_⟩
  unfold ys
  rw [popEq (Q:=cut a c W (3*a+i)) (by
    intro z l u;change cut a c R _ z ↔ _
    unfold cut;rw [eq z l u])]
  exact y

theorem Deck.turn (l:n<t) (u:t<k+n) (o:ys a k (cut a c P (3*a+t))%2=1) :
    ¬goodAt a c off P (3*a+t):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have big : k+4<t:=by
    have h:=o;unfold ys at h
    obtain ⟨z,l',r,v⟩:=popPoint (show pop (cut a c P (3*a+t)) (4*a+k+1) (5*a)≠0 by omega)
    have :=p.cap _ v.1;unfold cut D at v;omega
  obtain ⟨i,r,w,b,h,v⟩:=p.neutral s l u o
  let T:=duo a c P (3*a+t) (3*a+i)
  refine Answer.reject (y:=3*a+i) ⟨p.upper _ l (by omega),h,
    smallOdd s (P:=T) (CrestPass.kept s.toSize p.f (by omega) (by omega))
    ⟨⟨p.q0,by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨p.q1,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    ⟨⟨p.head,by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_ v⟩
  · rcases b with rfl|rfl
    · exact fun g=>p.gap g.1.1
    exact fun g=>g.2 (.inl rfl)
  · rw [Nat.add_assoc]
    exact iff_of_true ⟨⟨by rw [show 4*a=3*a+a by omega];exact p.upper _ (by omega) (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩
      ⟨⟨p.upper _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z pz l;have :=p.cap _ pz.1.1;unfold T duo cut D at pz;omega
  unfold hs T duo
  rw [←Narrow.toggle (by omega) (by omega) h c,
      ←Narrow.toggle (by omega) (by omega) (p.upper t l (by omega)) c]
  have :=p.d;unfold hs at this;omega
#print axioms Deck.turn
end
end Screen.DuoPass.Film
