import TinyEightRoofLeaf
namespace Interval.Eight.Roof
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 120000
variable {a g m n i j k l z x y t b r e h s : Nat} {P Q:Board}

theorem View.see (lo:31≤a) (b:View a P m) : Cube.View a P (face m) := by
  refine ⟨by unfold face;omega,?_⟩
  intro i l
  rw [face,Nat.testBit_two_pow_mul_add _ (by decide:63<2^6),Cube.cell]
  split
  · rename_i t
    rw [show 63=2^6-1 by decide,Nat.testBit_two_pow_sub_one]
    simp [t,b.full i (by omega)]
  rw [←b.topDigits,Jet.digBit _ _ (by omega),show a-7+(i-6)=a-13+i by omega]

theorem View.light (lo:31≤a) (hg:g=3∨g=4) (b:View a P m) :
    Regular.light g (face m) ↔ Regular.mark a g P := by
  have v:=b.see lo
  rcases hg with rfl|rfl
  · have p:Cube.west a P≠0:=by
      rw [Cube.west,popfull (fun z _ _=>b.full z (by omega))];omega
    rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok lo v]
    simp only [p,false_and,false_or];exact Iff.rfl
  have p:pop P 6 (a-16)≠0:=by
    rw [popfull (fun z _ _=>b.full z (by omega))];omega
  rw [Regular.mark,ite_eq_right (by decide),Next.gTrig_read v]
  simp only [p,false_and,or_false];exact Iff.rfl

theorem Row.head (lo:31≤a) (b:Row a P m) : let k:=beginAt m 0
    6≤k ∧ k≤12 ∧ P (a+k) ∧ ∀ z,a+6≤z→z<a+k→¬P z := by
  unfold beginAt
  dsimp
  rcases b.1.seek lo (by decide:6+6≤12) 12 with ⟨l,r,p,h⟩|⟨e,q⟩
  · exact ⟨l,by omega,p,h⟩
  rw [e];exact ⟨by decide,by decide,b.2 _ (by omega) (by omega),q⟩

theorem Row.first (lo:31≤a) (b:Row a P m) (l:7≤x) (t:x<a-7) :
    Chain.First a (cut a 8 P x) (a+beginAt m 0) := by
  obtain ⟨d,k,p,h⟩:=b.head lo
  by_cases r:beginAt m 0<x
  · exact Or.inr ⟨by omega,by omega,⟨p,by unfold D;omega⟩,fun z u v f=>h z u v f.1⟩
  left;apply pop0
  rintro z u v ⟨f,n⟩
  exact h z u (by unfold D at n;omega) f

theorem Row.tally (lo:31≤a) (b:Row a P m) (l:7≤x) (t:x<a-7) :
    Chain.stock a (cut a 8 P x)=ct m 6 (min x 12)+(x-12) := by
  have h:pop (cut a 8 P x) (a+6) (a+x)=pop P (a+6) (a+x):=by
    apply popEq
    intro z u v;apply and_iff_left;unfold D;omega
  have e:pop (cut a 8 P x) (a+x) (2*a-7)=0:=
    pop0 (fun z u v p=>p.2 (by unfold D;omega))
  rw [Chain.stock,Rim.popAdd _ (show a+6≤a+x by omega) (show a+x≤2*a-7 by omega),e,h,Nat.add_zero]
  by_cases q:x≤12
  · rw [Nat.min_eq_left q,b.1.ct lo _ q,show x-12=0 by omega,Nat.add_zero]
  rw [Nat.min_eq_right (by omega),Rim.popAdd _ (show a+6≤a+12 by omega) (show a+12≤a+x by omega),
    b.1.ct lo _ (by decide),popfull (fun y l u=>b.2 y l (by omega)),show a+x-(a+12)=x-12 by omega]

def center (g m x:Nat) := (Chain.stable g 1 ((ct m 6 (min x 12)+(x-12))%2) (beginAt m 0%2)).testBit (m%8192)

theorem Row.noV (lo:31≤a) (b:Row a P m) (e:v m=0) : ∀ y,P y→y<2*a ∨ 3*a-6≤y := by
  intro y p
  by_cases l:3*a-6≤y
  · exact Or.inr l
  left
  apply (b.1.shrink lo).done lo (Nat.mod_lt _ (by decide))
  · unfold v at *;omega
  exact ⟨p,by have:=b.1.cap _ p;omega⟩

theorem Row.center (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (b:Row a P m)
    (l:7≤x) (t:x<a-7) (u:12≤x ∨ v m=0) :
    Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔ Roof.center g m x := by
  have cap:∀ y,cut a 8 P x y → y<2*a-7:=by
    rintro y ⟨p,n⟩
    have:=b.1.cap _ p
    unfold D at n
    rcases u with r|r
    · omega
    have:=b.noV lo r y p;omega
  have above:∀ d,a-16≤d→d≤a-7→a-23≤pop (cut a 8 P x) 6 d:=by
    intro d h y
    by_cases e:x<d
    · have v:=popDrop (Q:=cut a 8 P x) (by omega:6≤x) e (b.1.full _ t) (fun z u r=>by
        rw [cut];apply and_congr_right;intro _;unfold D;omega)
      rw [popfull (fun z _ r=>b.1.full z (by omega))] at v;omega
    rw [popfull (fun z u r=>⟨b.1.full _ (by omega),by unfold D;omega⟩)];omega
  have v:=popDrop (Q:=cut a 8 P x) (by omega:6≤x) t (b.1.full _ t) (fun z u r=>by
    rw [cut];apply and_congr_right;intro _;unfold D;omega)
  rw [popfull (fun z _ r=>b.1.full z r)] at v
  have many:4≤Chain.west a g (cut a 8 P x):=by
    unfold Chain.west Chain.edge;split <;>exact Nat.le_trans (by omega:4≤a-23) (above _ (by omega) (by omega))
  rw [Chain.major lo hg (b.1.front.cutAt (by omega)) (fun i h=>⟨b.1.full i (by omega),by unfold D;omega⟩)
    cap ((b.1.see lo).center lo (by omega) t) (b.first lo l t) many, b.tally lo l t,
    show pop (cut a 8 P x) 6 (a-7)%2=1 by omega, Nat.add_sub_cancel_left,
    show face m/64=m%8192 by unfold face;omega]
  exact Iff.rfl

end
end Interval.Eight.Roof
