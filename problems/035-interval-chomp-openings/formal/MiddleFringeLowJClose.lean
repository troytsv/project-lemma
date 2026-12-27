import MiddleFringeLowJBand

namespace Screen.Coast.LowJ
open Interval Current.Wide.Arch Screen.DuoPass Screen.DuoPass.FanFifth
noncomputable section
variable {a c k m x y z i j t v : Nat} {P Q : Board}
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.DuoPass.EdgeFifth.Solo

theorem Slice.arc (s : Bounds a c k m) (p : Slice a c k m P)
    (l : 3≤i) (u : i<m) (o:i%2=1)
    (d : (i=3 ∧ m-1≤j ∧ j≤k+3) ∨ (i≤m-3 ∧ m<j ∧ j≤k) ∨
      (i≤m-3 ∧ k+(i-1)≤j ∧ j≤k+i) ∨ i=m-1 ∧ j=k+i) :
    Answer a c P (3*a+i) (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have b : i<j ∧ j<k+m := by omega
  let R:=Interval.duo a c P (3*a+i) (3*a+j)
  refine ⟨(p.q _ (by omega)).mpr (by omega),⟨(p.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,
    Arc.loss s (P:=R) (i:=i) (j:=j) (v:=0)
      ⟨CrestPass.kept s.toSize p.f (by omega) (by omega),l,u,o,d,.inl rfl,?_,
      ⟨⟨p.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_⟩⟩
  · intro z v;unfold R Interval.duo cut
    rw [p.q _ v,show ¬D a c (3*a+i) (3*a+z) ↔ z≠i by unfold D;omega,
      show ¬D a c (3*a+j) (3*a+z) ↔ z≠j by unfold D;omega];omega
  · intro z t e
    have w:z≠4*a+2:=by rintro rfl;exact p.two t.1.1
    have h:=t.1.2;have q:=t.2;unfold D at h q
    by_cases g:z<4*a+k+2
    · omega
    have :=(p.cap _ (by omega)).mp t.1.1;omega
  intro z a' b' c'
  have e (y) (g:y<i) : R (4*a+y) ↔ P (4*a+y) := by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  rw [e _ b',e _ (by omega),p.twin _ a' (by omega) c']

theorem Slice.small (s : Bounds a c k m) (p : Slice a c k m P)
    (q : P x) (b : x≤4*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases t:x≤3*a
  · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega)) ((p.q 1 (by omega)).mpr (by omega))
      ((p.q (k-1) (by omega)).mpr (by omega)) x t
  by_cases d:x=4*a
  · subst x;exact ((p.zeroX s).flip (by unfold D;omega)).reject
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have h:=(p.q z (by omega)).mp q
  by_cases r:z=1
  · subst z;exact (p.one s ((p.cap (4*a+k+3) (by omega)).mpr (by omega)) (by omega)).reject
  by_cases v:z=2
  · subst z;exact (p.zeroX s).reject
  by_cases g:z≤m-2
  · by_cases y:z%2=1
    · exact (p.arc s (by omega : 3≤z) (by omega) y (j:=m+1) (by omega)).reject
    exact ((p.shore s (i:=2) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases w:z≤k+3
  · exact ((p.arc s (by omega : 3≤3) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases a':z=k+(m-2)
  · exact ((p.shore s (i:=2) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases o:(z-k)%2=1
  · exact ((p.arc s (by omega : 3≤z-k) (by omega) o (j:=z) (by omega)).flip (by unfold D;omega)).reject
  exact ((p.arc s (by omega : 3≤z-k+1) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject

theorem Slice.next (s : Bounds a c k m) (p : Slice a c k m P)
    (l : 4*a+1<x) (u : x<4*a+k+2) (q : P x) :
    ∃ y,cut a c P x y ∧ Slice a c k m (Interval.duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have neq:x≠4*a+2:=by rintro rfl;exact p.two q
  have step : ∃ y,P y ∧ x≠y ∧ 4*a+2<y ∧ y<4*a+k+2 ∧
      (4*a+m<x ∧ 4*a+m<y ∨ ∃ i,3≤i ∧ i<m ∧ i%2=1 ∧
        (4*a+i=x ∧ 4*a+(i+1)=y ∨ 4*a+i=y ∧ 4*a+(i+1)=x)) := by
    by_cases d:4*a+m<x
    · obtain ⟨y,l,u,g,e⟩:=popOther (by omega : 4*a+m+1≤x) u q p.mid
      exact ⟨y,g,e.symm,by omega,u,.inl ⟨d,by omega⟩⟩
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
    by_cases h:z%2=1
    · exact ⟨4*a+(z+1),(p.twin z (by omega) (by omega) h).mp q,by omega,by omega,by omega,
        .inr ⟨z,by omega,by omega,h,.inl ⟨rfl,rfl⟩⟩⟩
    have b:=p.twin (z-1) (by omega) (by omega) (by omega)
    rw [show z-1+1=z by omega] at b
    exact ⟨4*a+(z-1),b.mpr q,by omega,by omega,by omega,
      .inr ⟨z-1,by omega,by omega,by omega,.inr ⟨rfl,by omega⟩⟩⟩
  obtain ⟨y,r,d,l',u',t⟩:=step
  obtain ⟨g,h,w⟩:=Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) q r d c
  refine ⟨y,⟨r,by unfold D;omega⟩,CrestPass.kept s.toSize p.f (by omega) (by omega),
    fun z l=>(g _ (by omega)).trans (p.q _ l),(h _ (by omega)).mpr ⟨p.tip,by omega⟩,
    fun r=>p.two r.1.1,?_,?_,?_⟩
  · intro z b e o
    rw [h _ (by omega),h _ (by omega),p.twin _ b e o]
    apply and_congr_right;intro
    rcases t with a'|⟨i,a,b,d,v⟩ <;> omega
  · rcases t with a'|⟨i,a,b,d,v⟩
    · have e:=w (4*a+m+1) (4*a+k+2) (by omega) u (by omega) u' (by omega)
      have :=p.mid;omega
    rw [popEq (Q:=P) (by intro z e f;rw [h _ (by omega),and_iff_left (by omega)])]
    exact p.mid
  intro z l;rw [duo_eq,p.cap _ l]
  apply and_iff_left_of_imp
  intro b;unfold Gone D;omega

theorem Slice.loss (s : Bounds a c k m) (p : Slice a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,q,r⟩
    by_cases low:x≤4*a
    · exact p.small s q low ⟨q,r⟩
    by_cases big:4*a+k+2≤x
    · exact ((p.one s q big).flip (by unfold D;omega)).reject ⟨q,r⟩
    by_cases x1:x=4*a+1
    · subst x;exact ((p.three s).flip (by unfold D;omega)).reject ⟨q,r⟩
    obtain ⟨y,d,h⟩:=p.next s (by omega) (by omega) q
    have dec:=size_down (Q:=Interval.duo a c P x y) (fun _ p=>p.1.1) q
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    exact (recursion.mp r).2 ⟨y,d,ih _ (n ▸ dec) h rfl⟩
#print axioms Slice.loss
end
end Screen.Coast.LowJ
