import NearLineMiddleSwitchTrace
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Trace.paired (u : Trace P l r m)
    (e : m=1) (a : l≤x) (b : x<r) (p : P x) :
    ∃ j,l≤j ∧ j+1<r ∧ (j-l)%2=1 ∧ P j ∧ P (j+1) ∧ (x=j ∨ x=j+1) := by
  induction u with
  | empty => omega
  | @skip j n t d ih =>
    have ne : x≠j:=fun g=>d (g ▸ p)
    obtain ⟨y,b,r,g,h,w,f⟩:=ih e (by omega)
    exact ⟨y,b,by omega,g,h,w,f⟩
  | @take j d n t u k o w v ih =>
    have := t.lower
    by_cases h : x<j
    · obtain ⟨y,b,r,g,h,f,e⟩:=ih (by omega) h
      exact ⟨y,b,by omega,g,h,f,e⟩
    exact ⟨j,by omega,by omega,by omega,w,v,by omega⟩

theorem Trace.odd (u : Trace P l r 1) (o : (r-l)%2=1) :
    ¬P l ∧ pairs P (l+1) r := by
  have :=u.lower
  constructor
  · intro p;obtain ⟨y,b,r,g,h,w,f⟩:=u.paired rfl (by omega) (by omega) p;omega
  intro i j k e;constructor
  · intro p
    obtain ⟨y,b,r,g,h,w,f⟩:=u.paired rfl (by omega) (by omega) p
    rwa [show i=y by omega]
  intro p
  obtain ⟨y,b,r,g,h,w,f⟩:=u.paired rfl (by omega) (by omega) p
  rwa [show i=y by omega]

theorem Trace.extend (u : Trace P l i m) (a : i≤r) (b : (i-l)%2=m%2) (p : 0<m)
    (d : pairs P i r) (e : r%2=i%2) : Trace P l r m := by
  have :=u.lower
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : r=i
    · exact h.symm ▸ u
    have v : Trace P l (r-2) m:=ih _ (by omega) (by omega)
      (d.sub (Nat.le_refl _) (by omega) rfl) (by omega)
    have w:=d (r-2) (by omega) (by omega) (by omega)
    rw [show r=r-2+2 by omega]
    by_cases x : P (r-2)
    · exact .take v p (by omega) (by omega) x (w.mp x)
    exact .skip (.skip v x) (fun d=>x (w.mpr d))

theorem shiftOnly (v : l<r) (o : (r-l)%2=1) (b : ¬P l) (j : pairs P (l+1) r) :
    Trace P l r 1 :=
  (Trace.skip (Trace.empty (m:=1)) b).extend (by omega) (by omega) (by omega) j (by omega)

#print axioms shiftOnly
end
end NearPass.Switch
