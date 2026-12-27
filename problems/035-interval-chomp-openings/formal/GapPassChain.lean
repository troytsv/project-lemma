import GapPassOuter
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

variable (s : Bounds a c k n) (p : Lag a c k n i P)
include s p
theorem Lag.clear (h:LowCap a c k n) (px:P x) (u:x≤5*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  by_cases b:x≤3*a
  · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega))
      ((p.q 1 (by omega)).mpr (by omega)) ((p.q (k-1) (by omega)).mpr (by omega)) x b
  by_cases w:4*a<x
  · rcases Lag.bound s p px with l|l
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
      exact ((Lag.cross s p (t:=n+i) (x:=t) (by omega) (by omega) (by omega) (by omega)).flip
        (by unfold D;omega)).reject
    exact ((Lag.wing s p l.1 u px).flip (by unfold D;omega)).reject
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  by_cases e:t=1
  · subst t;exact (Lag.wing s p (by omega) (by omega) p.b).reject
  by_cases z:t<n
  · by_cases o:t%2=1
    · exact (Lag.odd s p (by omega) z o).reject
    exact (Lag.even s p (by omega) z (by omega) ((p.q _ (by omega)).mp px)).reject
  by_cases g:t=n
  · subst t
    by_cases r:P (5*a+1)
    · obtain ⟨y,j,v,py,d⟩:=popOther (by omega) (by omega) r p.be
      exact (Lag.endOn s p r (by omega) v py).reject
    exact (Lag.endOff s p r).reject
  by_cases j:t≤k+i+1
  · exact (Lag.cross s p (t:=t) (x:=1) (by omega) (by omega) (by omega) j).reject
  by_cases o:(t-k)%2=0
  · exact (Lag.outer s p h (t:=t) (by omega) (by omega) o).reject
  have r:=(Lag.outer s p h (t:=t-1) (by omega) (by omega) (by omega)).flip (by unfold D;omega)
  rw [show t-1+1=t by omega] at r
  exact r.reject

theorem Lag.high (lx:5*a<x) (ly:5*a<y) (px:P x) (py:P y) (ne:y≠x) :
    Lag a c k n i (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.idx
  have r:=p.cap x px;have u:=p.cap y py
  have pc:cut a c P x y:=⟨py,by unfold D;omega⟩
  refine ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),p.idx,
    by intro z w;unfold duo cut D;rw [p.q _ w];omega,
    by intro z w;unfold duo cut D;rw [p.top _ w];omega,
    ⟨⟨p.b,by unfold D;omega⟩,by unfold D;omega⟩,fun z h=>p.cap z h.1.1,?_⟩
  have d:=popDrop (P:=P) (Q:=cut a c P x) (by omega : 5*a+1≤x) r px (by
    intro z j w;unfold cut D;exact and_congr_right fun _=>by omega)
  have g:=popDrop (P:=cut a c P x) (Q:=duo a c P x y) (by omega : 5*a+1≤y) u pc
    (by intro z j w;exact and_congr_right fun _=>by unfold D;omega)
  have :=p.be;omega

theorem Lag.winReply (h:LowCap a c k n) : Loss a c off P := by
  induction t:count P (5*a+i) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤5*a
    · exact Lag.clear s p h l q ⟨l,d⟩
    obtain ⟨y,j,u,py,e⟩:=popOther (by omega) (p.cap _ l) l p.be
    have :=p.idx;have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.cap _ l
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) l
      (fun p=>p.1.2 (.inl rfl)) (5*a+i) (p.cap _ l)
    exact (Interval.recursion.mp d).2 ⟨y,⟨py,by unfold D;omega⟩,ih _ (t ▸ dec)
      (Lag.high s p (by omega) (by omega) l py e) rfl⟩

#print axioms Lag.winReply
end
end Screen.Coast.GapPass
