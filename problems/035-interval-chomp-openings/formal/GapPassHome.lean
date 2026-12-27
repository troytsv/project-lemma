import GapPassHomePlay
import DuoPassFilmHome
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem highLoose (s:Bounds a c k n) (f:Room a c (4*a) P) (a0:¬P (4*a))
    (il:2≤i) (iu:i+2≤n) (ie:i%2=0) (head:∀ z,4*a<z → z<4*a+i → P z)
    (miss:¬P (4*a+i)) (one:P (4*a+k+1)) (cap:∀ z,P z → z<5*a)
    (l:5≤r) (u:r≤n) (e:r%2=1) : ¬goodAt a c off P (3*a+(k+r)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let t:=1+pop P (4*a+2) (4*a+k+1)%2
  have ht:1≤t ∧ t≤2:=by unfold t;omega
  let T:=duo a c P (3*a+(k+r)) (3*a+(k+t))
  have low:Room a c (3*a) P:=⟨f.toReady,fun z l r=>f.haveAt z l (by omega)⟩
  have h:=f.haveAt (3*a+(k+r)) (by omega) (by omega)
  have g:cut a c P (3*a+(k+r)) (3*a+(k+t)):=⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  have left (z) (l:4*a<z) (r:z≤4*a+k): T z ↔ P z:=by
    unfold T duo cut;rw [and_iff_left (by unfold D;omega),and_iff_left (by unfold D;omega)]
  have top (z) (v:T z):z≤4*a+k+1:=by
    have :=cap _ v.1.1;have :=v.2;unfold D at this;omega
  refine Answer.reject (y:=3*a+(k+t)) ⟨h,g,Shade.Stack.play (P:=T) (i:=i) (r:=r) s
    ⟨kept s.toSize low (by omega) (by omega),
      fun z u=>⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      fun w=>a0 w.1.1,by omega,by omega,fun w=>w.1.2 (.inl rfl),
      fun z l r=>⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      top,fun w=>miss w.1.1,fun z l r=>(left _ l (by omega)).mpr (head _ l r),?_,?_⟩⟩
  · refine Shade.twice (by omega) (by omega) h (by omega) (by omega) g ?_
    unfold hs
    rw [popSingle (x:=a) (by omega) (by omega) (by
      unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact a0)]
    intro z l u h
    apply Classical.byContradiction;intro b
    exact h (f.haveAt _ (by omega) (by omega))
  rw [Rim.popAdd _ (j:=4*a+k+2) (by omega) (by omega),
    pop0 (l:=4*a+k+2) (by intro z l r v;have :=top _ v;omega),
    grow _ (by omega),popEq (Q:=P) (by intro z l r;exact left _ (by omega) (by omega))]
  have eq:T (4*a+k+1) ↔ t=2:=by unfold T duo cut D;rw [and_iff_right one];omega
  by_cases b:t=2
  · rw [bit1 (eq.mpr b)];unfold t at b;omega
  rw [bit0 (fun w=>b (eq.mp w))];unfold t at b;omega

theorem Home.highOdd (s:Bounds a c k m) (h:Home a c k m i P) (l:i+1<r)
    (u:r≤m) (e:r%2=1) (_y:pop P (4*a+k+3) (4*a+k+r)%2=0) :
    ¬goodAt a c off P (3*a+(k+r)):=by
  have :=h.il
  exact highLoose s h.f h.a0 (by omega) h.iu h.ie h.head h.miss
    (h.fill _ (by omega) (by omega)) h.cap (by omega) u e

#check highLoose
#check Home.highOdd
#print axioms Home.highOdd
end
end Screen.DuoPass.Film
