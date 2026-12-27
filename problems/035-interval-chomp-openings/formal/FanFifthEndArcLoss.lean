import FanFifthEndCross
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo

theorem Arc.next (s : Bounds a c k m) (p : Arc a c k m i j v P)
    (l : 4*a+1<x) (q : P x) :
    ∃ y,cut a c P x y ∧ Arc a c k m i j v (Interval.duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.u
  obtain ⟨b,t,w⟩:=p.cap _ q l
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
  have e:=p.odd
  let u:=if z%2=1 then z else z-1
  let y:=4*a+(if u=z then z+1 else z-1)
  have d : 3≤u ∧ u+1<i ∧ u%2=1 ∧ (u=z ∧ y=4*a+(u+1) ∨ u+1=z ∧ y=4*a+u) := by
    unfold y u;repeat' first | omega | split
  have c₁ : P y := by
    have h:=p.twin u d.1 (by omega) (by omega)
    rcases d.2.2.2 with ⟨r,b⟩|⟨r,b⟩
    · rw [b,←h,r];exact q
    rw [b,h,r];exact q
  obtain ⟨g,h,_⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) q c₁ (by omega) c
  refine ⟨y,⟨c₁,by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),
    p.l,p.u,p.odd,p.key,p.mark,fun z l=>(g _ (by omega)).trans (p.q _ l),
    (h _ (by omega)).mpr ⟨p.tip,by omega⟩,fun _ r l=>p.cap _ r.1.1 l,?_⟩
  intro t l u e
  rw [h _ (by omega),h _ (by omega),p.twin _ l u e]
  apply and_congr_right;intro;omega

theorem Arc.xtra (s : Bounds a c k m) (p : Arc a c k m i j 0 P)
    (b : 4≤x) (d : x<i) (e : x%2=0) :
    cut a c P (3*a+x) (3*a+3) ∧ Arc a c k m i j x (Interval.duo a c P (3*a+x) (3*a+3)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.u
  have t:=p.key
  let R:=Interval.duo a c P (3*a+x) (3*a+3)
  have none (z) (l:4*a+1<z) (r:R z) : False := by
    have :=p.cap _ r.1.1 l;exact r.2 (by unfold D;omega)
  refine ⟨⟨(p.q 3 (by omega)).mpr (by omega),by unfold D;omega⟩,kept s.toSize p.f (by omega) (by omega),
    p.l,p.u,p.odd,t,.inr ⟨b,d,e⟩,?_,⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ r l=>(none _ l r).elim,?_⟩
  · intro z l;unfold Interval.duo cut
    rw [p.q _ l,show ¬D a c (3*a+x) (3*a+z) ↔ z≠x by unfold D;omega,
      show ¬D a c (3*a+3) (3*a+z) ↔ z≠3 by unfold D;omega]
    omega
  intro z l u h;exact iff_of_false (none _ (by omega)) (none _ (by omega))

theorem Arc.loss (s : Bounds a c k m) (p : Arc a c k m i j v P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P v with
  | ind t ih =>
    have l:=p.l;have u:=p.u;have e:=p.odd;have b:=p.key;have w:=p.mark
    have q0:P (3*a):=(p.q 0 (by omega)).mpr (by omega)
    have q1:=(p.q 1 (by omega)).mpr (by omega)
    have res : ∃ z,m<z ∧ z≤k ∧ P (3*a+z) := by
      by_cases h:j=k-1
      · exact ⟨k-2,by omega,by omega,(p.q _ (by omega)).mpr (by omega)⟩
      exact ⟨k-1,by omega,by omega,(p.q _ (by omega)).mpr (by omega)⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,r⟩
    by_cases low:x≤3*a
    · by_cases g:x≤2*a+k ∨ x=3*a
      · exact Narrow.lowD s p.f q0 q1 x g ⟨q,r⟩
      let T:Board:=fun z=>P z ∧ z<4*a
      have f : Room a c (3*a) T :=
        ⟨⟨⟨fun _ r=>p.f.ok.1 _ r.1,fun y v x d u w=>⟨p.f.ok.2 y v.1 x d u w,by have :=v.2;omega⟩⟩,
          fun _ l u=>⟨p.f.gen _ l u,by omega⟩⟩,fun _ l u=>⟨p.f.haveAt _ l u,by omega⟩⟩
      have parity : pop (CrestPass.hole a T) 1 (a+1)%2=0 := by
        have top:P (3*a+a):=(p.q _ (by omega)).mpr (by omega)
        have o:=popDrop (P:=CrestPass.hole a T) (Q:=CrestPass.hole a P) (by omega : 1≤a)
          (by omega : a<a+1) (fun h=>by have :=h.2;omega) (by
            intro z l u;unfold CrestPass.hole T;by_cases g:z=a
            · subst z;simp [top]
            rw [and_iff_left g,and_iff_left (by omega)])
        have c₁:=p.holes s;unfold FifthHigh.hs at c₁;omega
      obtain ⟨z,l,u,qz⟩:=res
      have lose:=Narrow.bareAny s f ⟨q0,by omega⟩ (fun z h=>by have :=h.2;omega)
        (.inl ⟨q1,by omega⟩) parity ⟨z,l,u,qz,by omega⟩
      have eq : cut a c T x=cut a c P x := by
        funext y;apply propext
        refine ⟨fun p=>⟨p.1.1,p.2⟩,fun r=>⟨⟨r.1,?_⟩,r.2⟩⟩
        have h : y≤4*a+m := by
          by_cases d:y≤4*a+1
          · omega
          have :=p.cap _ r.1 (by omega);omega
        have :=r.2;unfold D at this;omega
      exact (recursion.mp lose).2 ⟨x,⟨q,by omega⟩,by rwa [eq]⟩
    by_cases big:4*a+1<x
    · obtain ⟨y,d,h⟩:=p.next s big q
      have dec:=size_down (Q:=Interval.duo a c P x y) (fun _ p=>p.1.1) q
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by have :=p.cap _ q big;omega)
      exact (recursion.mp r).2 ⟨y,d,ih _ (n ▸ dec) h rfl⟩
    by_cases y:x=4*a+1
    · subst x
      have t:=p.cross s (by omega : 2≤a) (by omega) ((p.q _ (by omega)).mpr (by omega)) (.inr (.inl (by omega)))
      exact (t.flip (by unfold D;omega)).reject ⟨q,r⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
    by_cases one:z=1
    · subst z;exact (p.one s).reject ⟨q,r⟩
    by_cases small:v≠0 ∨ i≤z ∨ z=2 ∨ z%2=1
    · exact (p.cross s (by omega) (by omega) q small).reject ⟨q,r⟩
    obtain rfl:v=0:=by omega
    obtain ⟨d,h⟩:=p.xtra s (by omega : 4≤z) (by omega) (by omega)
    have dec:=size_down (Q:=Interval.duo a c P (3*a+z) (3*a+3)) (fun _ p=>p.1.1) q
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp r).2 ⟨_,d,ih _ (n ▸ dec) h rfl⟩
#print axioms Arc.loss
end
end Screen.DuoPass.FanFifth
