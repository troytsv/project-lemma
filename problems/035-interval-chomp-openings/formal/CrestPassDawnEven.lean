import CrestPassDawnDive
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem even23 (s : Bounds a c k m) (g : EvenY a c k m)
    (t : Last a c k m) (h : Rail a c k P) (d : hs a P%2=1) (mid : Mid a k m P)
    (q : ¬P (3*a+2)) (r : ¬P (3*a+3)) (z : ∀ j, 4≤j → j≤m-2 → P (3*a+j))
    (last : P (3*a+(k+m))) (e : ys a k P%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases l : x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q1 (mid _ (by omega) (by omega)) _ l ⟨p,b⟩
    by_cases w : 4*a≤x
    · rcases h.top _ p w with rfl|⟨a',u⟩
      · exact stepOff s g h d mid ⟨2,by omega,by omega,q⟩ ⟨p,b⟩
      obtain ⟨y,l',u',p',j⟩:=popOther (by omega : 4*a+k+1≤x) u p e
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) u
      have rail:=(h.trim s (x:=x) (by omega) u (.inr a')).trim s (x:=y) (by omega) u' (.inr (by omega))
      have kept (i) (l : i<a) (d : P (3*a+i)) : duo a c P x y (3*a+i) :=
        ⟨⟨d,by unfold D;omega⟩,by unfold D;omega⟩
      refine (Interval.recursion.mp b).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (n ▸ dec)
        rail (by rw [extra (by omega),extra (by omega)];exact d)
        (fun j l u=>kept _ (by omega) (mid _ l u))
        (fun p=>q p.1.1) (fun p=>r p.1.1)
        (fun j l u=>kept _ (by omega) (z _ l u)) (kept _ (by omega) last) ?_ rfl⟩
      have t':=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p p' j.symm
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      unfold ys at e ⊢;unfold duo at t';omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
    by_cases a' : i=1
    · subst i
      have f : Room a c (3*a) (cut a c P (3*a+1)) := ⟨h.f.toReady.keep s.toSize (by omega),
        fun x l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
      exact (Interval.recursion.mp b).2 ⟨_, down s f ⟨h.q0,by unfold D;omega⟩
        (fun p=>p.2 (.inl rfl)) (iff_of_false (fun p=>q p.1) (fun p=>r p.1))
        (fun j l u=>⟨z _ l u,by unfold D;omega⟩) ⟨last,by unfold D;omega⟩
        (by intro y p l;have :=h.top _ p.1 l;have :=p.2;unfold D at this;omega)⟩
    exact dive s g t h d mid q (by omega) (by omega) ⟨p,b⟩

#print axioms even23
end Dawn

end
end Screen.DuoPass.FifthHigh
