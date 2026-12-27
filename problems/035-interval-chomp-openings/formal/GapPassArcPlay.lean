import GapPassArcPairs
namespace Screen.Coast.Wing.BPos.Arc
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2700000
set_option maxRecDepth 5000
open Narrow GapPass.Pivot
variable {m:Nat}

theorem Rack.play (s:Bounds a c k n) (p:Rack a c k n i m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a+i) using Nat.strongRecOn generalizing P m with
  | ind v ih =>
    have :=p.idx
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,l,d⟩
    by_cases q:x≤3*a
    · exact Narrow.allLow s p.f (p.first 0 (by omega)) (p.first 1 (by omega))
        (p.upper _ (by omega) (by omega)) _ q ⟨l,d⟩
    by_cases w:5*a<x
    · obtain ⟨y,j,u,py,e⟩:=popOther (by omega) (p.cap _ l) l p.be
      have :=p.cap _ l
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) l
        (fun p=>p.1.2 (.inl rfl)) (5*a+i) (p.cap _ l)
      exact (Interval.recursion.mp d).2 ⟨y,⟨py,by unfold D;omega⟩,ih _ (t ▸ dec)
        (p.high s (by omega) (by omega) l py e) rfl⟩
    by_cases z:x=4*a
    · subst x;exact ((p.low s (x:=2) (by omega) (by omega) rfl).flip (by unfold D;omega)).reject ⟨l,d⟩
    by_cases r:4*a<x
    · rcases (p.top _ (by omega) (by omega)).mp l with e|rfl
      · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
        exact ((p.cross s (t:=n+j) (x:=j) (by omega) (by omega) (by omega) (by omega) (by omega) (.inr rfl)).flip
          (by unfold D;omega)).reject ⟨l,d⟩
      exact ((p.one s).flip (by unfold D;omega)).reject ⟨l,d⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤x by omega)
    by_cases e:j=1
    · subst j;exact (p.one s).reject ⟨l,d⟩
    by_cases g:n≤j
    · exact (p.cross s (x:=1) (by omega) (by omega) (by omega) g (by omega) (.inl rfl)).reject ⟨l,d⟩
    have : j≠n-1:=fun e=>p.gap (e ▸ l)
    by_cases h:j≤i ∧ j%2=0
    · exact (p.low s (by omega) h.1 h.2).reject ⟨l,d⟩
    by_cases o:j%2=1 ∧ j≤i ∨ j=i+1 ∧ i%2=1
    · exact (p.slant s (by omega) (by omega) o).reject ⟨l,d⟩
    obtain ⟨y,b,py,g⟩:=p.pair s (by omega) (by omega) l (by omega)
    have dec:=size_down (Q:=duo a c P (3*a+j) (3*a+y)) (fun _ p=>p.1.1) l
      (fun p=>p.1.2 (.inl rfl)) (5*a+i) (p.cap _ l)
    exact (Interval.recursion.mp d).2 ⟨_,py,ih _ (t ▸ dec) g rfl⟩

theorem loss (s:Bounds a c k n) (f:Room a c (3*a) P) (l:2≤i) (u:i≤n-2)
    (q:∀ t,t≤a → (P (3*a+t) ↔ t≠n-1))
    (top:∀ z,4*a≤z → z≤5*a → (P z ↔ (z<4*a+(n-1) ∧ z≠4*a+i) ∨ z=4*a+k+n))
    (cap:∀ z,P z → z<5*a+i)
    (ev:pop P (5*a+1) (5*a+i)%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  refine Rack.play s (m:=n-1) (i:=i) ⟨f,by omega,fun j v=>(q _ (by omega)).mpr (by omega),
    mt (q _ (by omega)).mp (by omega),fun j v r=>(q _ r).mpr (by omega),?_,top,cap,ev,?_⟩
  · intro j l u o;rw [q _ (by omega),q _ (by omega)];omega
  rw [popSingle (x:=n-1) (by omega) (by omega) (by unfold CrestPass.hole;rw [q _ (by omega)];omega)
    (by intro z l u h;unfold CrestPass.hole at h;rw [q _ (by omega)] at h;omega)]

#check loss
#print axioms Rack.play
#print axioms loss
end
end Screen.Coast.Wing.BPos.Arc
