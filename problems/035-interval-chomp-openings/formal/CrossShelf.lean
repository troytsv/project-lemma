import CrossPlace
namespace Screen.Coast.Cross.Shelf
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Strand

def Mate (a n x y z i j : Nat) :=
  (z=3*a ∨ z=4*a) ∧ 1≤i ∧ i≤n-1 ∧ i%2=1 ∧ i<j ∧ j≤n+1 ∧
  (i<n-1 → j=i+1) ∧ (z=4*a → i=n-1 → j=n+1) ∧
  (x=z+i ∧ y=z+j ∨ x=z+j ∧ y=z+i)

theorem Panel.mate (s:Bounds a c k n) (h:Panel a c k n P)
    (x) (p:P x) (lo:3*a<x) (loss : Loss a c off (cut a c P x)) :
    ∃ y z i j, P y ∧ Mate a n x y z i j := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.cap _ p
  by_cases u:x≤4*a
  · by_cases l:x≤3*a+(n-2)
    · obtain ⟨i,y,d,e,o,q,r⟩:=h.pair.mate (by omega) lo l p
      exact ⟨y,3*a,i,i+1,q,.inl rfl,d,by omega,o,by omega,by omega,fun _=>rfl,by omega,by omega⟩
    have g : ¬(3*a+(n+1)<x ∨ ¬P (4*a+(n+1))) :=
      fun g=>h.place s x ⟨by omega,g⟩ u p loss
    have xp : P (3*a+(n-1)):=h.tipQ (Classical.byContradiction (fun t=>g (.inr t)))
    have j : x≤3*a+(n+1):=Nat.le_of_not_gt (fun t=>g (.inl t))
    by_cases t:x=3*a+(n-1)
    · exact ⟨_,3*a,n-1,n,(h.tri.1.mp xp).1,.inl rfl,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨_,3*a,n-1,x-3*a,xp,.inl rfl,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases l:x≤4*a+(n-2)
  · obtain ⟨i,y,d,e,o,q,r⟩:=h.xp.mate (by omega) (by omega) l p
    exact ⟨y,4*a,i,i+1,q,.inr rfl,d,by omega,o,by omega,by omega,fun _=>rfl,by omega,by omega⟩
  have g:x≠4*a+n:=fun e=>h.no (e ▸ p)
  by_cases t:x=4*a+(n-1)
  · exact ⟨_,4*a,n-1,n+1,h.ep.mp (t ▸ p),.inr rfl,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  exact ⟨_,4*a,n-1,n+1,h.ep.mpr (by rwa [show 4*a+(n+1)=x by omega]),.inr rfl,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Panel.loss (s:Bounds a c k n) (h:Panel a c k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    by_cases lo:x≤3*a
    · exact Narrow.allLow s h.f h.q0 h.q ((h.mid (k-1) (by omega) (by omega)).mpr (by omega)) x lo ⟨p,b⟩
    obtain ⟨y,z,i,j,q,u,l,g,o,gt,jb,ne,skip,r⟩:=h.mate s x p (by omega) b
    let R:=duo a c P x y
    have keep (v) (m:v≤4*a) : R v ↔ P v ∧ v≠x ∧ v≠y := by
      simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
    have top (t) (l:1≤t) (u':t≤n+1) : R (4*a+t) ↔ P (4*a+t) ∧
        ((z=4*a ∧ t≠i ∧ t≠j) ∨ (z=3*a ∧ t<i)) := by
      simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
    have c₀ : Base a c k n R := by
      refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
        (keep _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩,?_,?_,?_,?_⟩
      · intro v l w o'
        rw [keep _ (by omega),keep _ (by omega),h.pair _ l w o']
        exact and_congr_right fun _=>by omega
      · rw [keep _ (by omega),keep _ (by omega),keep _ (by omega)]
        by_cases hit:z=3*a ∧ i=n-1
        · have xp:P (3*a+(n-1)):=by
            rcases r with r|r
            · rwa [← show x=3*a+(n-1) by omega]
            rwa [← show y=3*a+(n-1) by omega]
          obtain ⟨s1,s2⟩:=h.tri.1.mp xp
          simp only [xp,s1,s2,true_and]
          omega
        rw [and_iff_left (show 3*a+(n-1)≠x ∧ 3*a+(n-1)≠y by omega),
            and_iff_left (show 3*a+n≠x ∧ 3*a+n≠y by omega),
            and_iff_left (show 3*a+(n+1)≠x ∧ 3*a+(n+1)≠y by omega)]
        exact h.tri
      · intro v l w;rw [keep _ (by omega),h.mid v l w];omega
      rw [keep _ (by omega),keep _ (by omega),h.tip,and_iff_left (by omega),and_iff_left (by omega)]
    apply (recursion.mp b).2
    refine ⟨y,⟨q,by unfold D;omega⟩,?_⟩
    by_cases q1 : R (3*a+1)
    case neg =>
      have z0 :z=3*a ∧ i=1 :=by
        by_cases e:z=3*a ∧ i=1
        · exact e
        exact False.elim (q1 ((keep _ (by omega)).mpr ⟨h.q,by omega,by omega⟩))
      refine Base.stop s c₀ ?_ q1
      intro v w
      have :=h.cap _ w.1.1
      have :=w.1.2;have t:=w.2;unfold D at this t;omega
    have dec:=size_down (Q:=R) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine ih _ (t ▸ dec) (P:=R) ⟨c₀,q1,?_,fun v p=>h.cap _ p.1.1,?_,fun t=>h.no t.1.1,?_,?_⟩ rfl
    · rcases u with u|u
      · exact Narrow.two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c
      unfold Narrow.even
      rw [popEq (Q:=CrestPass.hole a P)]
      · exact h.d
      intro v l u
      unfold CrestPass.hole;rw [keep _ (by omega),and_iff_left (by omega)]
    · intro v l u' o'
      rw [top v l (by omega),top _ (by omega) (by omega),h.xp _ l u' o']
      exact and_congr_right fun _=>by omega
    · rw [top _ (by omega) (by omega),top _ (by omega) (by omega),h.ep]
      exact and_congr_right fun _=>by omega
    intro v
    rw [top _ (by omega) (by omega)] at v
    exact (keep _ (by omega)).mpr ⟨h.tipQ v.1,by have :=v.2;omega,by have :=v.2;omega⟩

#print axioms Panel.loss
end
end Screen.Coast.Cross.Shelf
