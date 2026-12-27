import WetEndShape
namespace Screen.Coast.Wet
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast.Narrow Screen.DuoPass.FifthHigh Screen.DuoPass.FifthHigh.ZeroRead
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Row.first (s : Bounds a c k m) (p : Row a c k m i v P) :
    Answer a c P (3*a+1) (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=p.pos;have :=p.lo;have :=p.hi
  let R:=duo a c P (3*a+1) (3*a-1)
  have full (z) (l:2≤z) (u:z≤a) (d:z≠a) : R (3*a+z) ↔ P (3*a+z) := by
    unfold R;rw [duo_eq]
    apply and_iff_left_of_imp
    intro b
    have : z≠k+m:=by intro y;subst z;exact p.hm b
    unfold Gone D;omega
  have cap (z) (g:R z) : z<4*a := by
    have :=p.cap _ g.1.1
    have r:=g.1.2;have t:=g.2;unfold D at r t;omega
  have q:=p.left 1 (by omega)
  have nd : ¬R (3*a+1):=fun h=>h.1.2 (.inl rfl)
  have hd : ∃ j,ZeroRead.Head a j R ∧ j≤m-4 := by
    have b : R (3*a+v):=(full _ (by omega) (by omega) (by omega)).mpr p.pivot
    have u : pop (fun z=>R (3*a+z)) 1 (v+1)≠0 := by
      rw [grow _ (by omega),bit1 (P:=fun z=>R (3*a+z)) b];omega
    obtain ⟨j,l,y,w,low⟩:=popMin u
    have : j≠1 := by rintro rfl;exact nd w
    refine ⟨j,⟨?_,by omega,w,low⟩,by omega⟩
    apply Classical.byContradiction;intro o
    have :=p.ev
    have r:=p.align (j-1) (by omega) (by omega) (by omega)
    rw [show j-1+1=j by omega] at r
    exact low _ (by omega : 1≤j-1) (by omega) ((full _ (by omega) (by omega) (by omega)).mpr
      (r ((full _ (by omega) (by omega) (by omega)).mp w)))
  obtain ⟨j,h,b⟩:=hd
  refine ⟨q,⟨p.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,
    back (P:=R) s ((p.f.toReady.keep s.toSize (by omega : 2*a≤3*a+1)).keep s.toSize (by omega))
      ⟨⟨p.left 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ h b cap ?_ ?_
      ((full _ (by omega) (by omega) (by omega)).mpr p.h2)
      (fun v=>p.hn v.1.1) (fun v=>p.hm v.1.1) ?_⟩
  · intro z u;unfold R;rw [duo_eq,and_iff_right (p.f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  · obtain ⟨t,r⟩:=p.mid
    by_cases e:pop (hole a R) (m+1) (k+1)=0
    · omega
    obtain ⟨z,l,u,g⟩:=popPoint e
    have only (y) (l:m+1≤y) (u:y<k+1) (w:hole a R y) : y=t := by
      apply Classical.byContradiction;intro d
      exact w ((full _ (by omega) (by omega) (by omega)).mpr (r _ (by omega) (by omega) d))
    rw [popSingle l u g (fun y x z b=>(only y x z b).trans (only _ l u g).symm)];omega
  have h:=toggle (a:=a) (by omega) (by omega) q c
  have :=p.debt;unfold hs at this
  have same:pop (hole a R) 1 a = pop (hole a (cut a c P (3*a+1))) 1 a := by
    apply popEq;intro z l u
    by_cases d:z=1
    · subst z;exact iff_of_true nd (fun g=>g.2 (.inl rfl))
    apply not_congr
    rw [full _ (by omega) (by omega) (by omega)];symm;exact and_iff_left (by unfold D;omega)
  have e:¬hole a (cut a c P (3*a+1)) a := by
    apply not_not_intro
    rw [show 3*a+a=4*a by omega]
    exact ⟨p.a0,by unfold D;omega⟩
  rw [grow _ (by omega : 1≤a),bit0 (show ¬hole a P a from fun w=>w (by
    rw [show 3*a+a=4*a by omega];exact p.a0)),grow _ (by omega : 1≤a),bit0 e] at h
  rw [grow _ (by omega : 1≤a),bit0 (show ¬hole a P a from fun w=>w (by
    rw [show 3*a+a=4*a by omega];exact p.a0))] at this
  rw [Rim.popAdd _ (j:=m+1) (by omega) (by omega),
    Rim.popAdd _ (j:=k+1) (by omega : m+1≤k+1) (by omega)] at same
  unfold weight;rw [show k+m+1=a by omega]
  omega

#print axioms Row.first
end
end Screen.Coast.Wet
