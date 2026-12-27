import ForkDryFanLake
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

open EdgeFifth.Solo
theorem Lake.matching (s : Bounds a c k m) (p : Lake a c k m i j P) (l:4≤x) (d:Match4 m x y) :
    Answer a c P (3*a+x) (3*a+(k+y)) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=d.range
  let R:=Interval.duo a c P (3*a+x) (3*a+(k+y))
  have top:R (4*a) ↔ P (4*a):=⟨fun v=>v.1.1,fun v=>⟨⟨v,by unfold D;omega⟩,by unfold D;omega⟩⟩
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    land (P:=R) (j:=x) s d l (kept s.toSize p.f (by omega) (by omega)) ?_ ?_⟩
  · intro z h;rw [top];unfold R Interval.duo cut D;rw [p.q _ h]
    by_cases e:P (4*a) <;> simp [e] <;> omega
  intro z h;have :=p.t _ h.1.1;have :=h.1.2;have :=h.2;unfold D at *;omega

theorem Lake.cross (s : Bounds a c k m) (p : Lake a c k m i j P) (x:Nat) (l:3*a<x) (v:x<4*a)
    (h:P x) (w:cut a c P x (4*a+k+u)) (t:i<u) (hi:u<m)
    (z:x≠3*a+(k+m-1)) : ¬goodAt a c off P x := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  have :=s.e;have d:=w.2;unfold D at d
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  have h₀:=(p.q b (by omega)).mp h
  by_cases a₂:b≤m-2
  · by_cases c:b%2=0
    · exact (p.matching (x:=b) (y:=b) s (by omega) ⟨b,by omega⟩).reject
    exact (p.matching (x:=b) (y:=b+1) s (by omega) ⟨b+1,by omega⟩).reject
  obtain ⟨g,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤b)
  by_cases c:g%2=0
  · exact ((p.matching (x:=g) (y:=g) s (by omega) ⟨g,by omega⟩).flip (by unfold D;omega)).reject
  exact ((p.matching (x:=g+1) (y:=g) s (by omega) ⟨g+1,by omega⟩).flip (by unfold D;omega)).reject

theorem Lake.next (s : Bounds a c k m) (p : Lake a c k m i j P) (v:P x) (l:4*a<x) :
    ∃ y, cut a c P x y ∧ Lake a c k m i j (Interval.duo a c P x y) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  obtain ⟨a₁,a₂⟩:=(p.t x v).resolve_left (by omega)
  obtain ⟨y,b₁,b₂,t,ne⟩:=popOther a₁ a₂ v p.e
  have h:cut a c P x y:=⟨t,by unfold D;omega⟩
  refine ⟨y,h,⟨p.keys,p.l,p.u,kept s.toSize p.f (by omega) (by omega),?_,fun _ w=>p.t _ w.1.1,?_,⟨⟨p.top,by unfold D;omega⟩,by unfold D;omega⟩⟩⟩
  · intro z b;unfold Interval.duo cut D;rw [p.q z b]
    by_cases e:P (4*a) <;> simp [e] <;> omega
  have :=removeTwo v h a₁ a₂ b₁ b₂ (by omega);have :=p.e;omega


#print axioms Lake.cross

end
end Screen.DuoPass.FanFifth.WideSplit

