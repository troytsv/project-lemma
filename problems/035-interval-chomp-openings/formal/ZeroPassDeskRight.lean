import ZeroPassDeskLeft
import DuoPassJSingle
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem byRight (s : Bounds a c k m) (h : Desk a c 0 P)
    (l : 2≤i) (u : i≤m) (e : pop P (4*a+k+i+1) (5*a)%2=0) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let R:=play2 a c i 1 P
  have t : Vect a c i 1 P R := vect s h (by omega) (by omega) (by omega) (by omega) (by omega)
  let Q : Board:=fun z=>R z ∧ z≤4*a
  let W : Board:=fun z=>R z ∧ 4*a<z
  have q : Y.Core a c m i Q := by
    refine ⟨⟨⟨⟨fun _ g=>t.room.ok.1 _ g.1,
      fun z p y d l r=>⟨t.room.ok.2 z p.1 _ d l r,by have :=p.2;omega⟩⟩,
      fun z b w=>⟨t.room.gen _ b w,by omega⟩⟩,
      fun z b w=>⟨t.room.haveAt _ b w,by omega⟩⟩,
      l,u,?_,?_,fun _ g=>g.2⟩
    · intro z b;unfold Q;rw [t.q _ (by omega)];omega
    refine ⟨?_,by omega⟩
    rw [show 4*a=3*a+a by omega,t.q _ (by omega)];omega
  have g : DuoPass.inside (4*a+k+i+1) (5*a) W := by
    intro z p
    obtain ⟨v,w⟩:=(t.top _ p.2).mp p.1
    have :=h.stop _ v;unfold Gone D at w;omega
  have m₁ : pop W (4*a+k+i+1) (5*a)=pop P (4*a+k+i+1) (5*a) := by
    apply popEq;intro z l u
    unfold W;rw [t.top z (by omega),and_iff_left (by omega)]
    exact and_iff_left (by unfold Gone D;omega)
  have d:=Y.rise s q g (by rwa [m₁])
  have eq : augment Q W=R := by
    funext z;apply propext
    refine ⟨fun p=>p.elim And.left And.left,fun p=>?_⟩
    by_cases v:z≤4*a
    · exact .inl ⟨p,v⟩
    exact .inr ⟨p,by omega⟩
  rw [eq] at d
  exact deny s h (by omega) (by omega) (by omega) (by omega) (by omega) d

theorem byBoth (s : Bounds a c k m) (h : Desk a c 0 P)
    (l : 4≤j) (d : j<i) (u : i<m) (o : j%2=0)
    (x : P (4*a+j)) (early : ∀ z,3≤z → z<j → ¬P (4*a+z))
    (ev : pop P (4*a+k+i+1) (5*a)%2=1) :
    ¬goodAt a c off P (3*a+i) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  let b:=if i=j+1 then a else j+1
  have bb : (i=j+1 ∧ b=a) ∨ (j+1<i ∧ b=j+1) := by unfold b;split <;> omega
  let R:=play2 a c i b P
  have t : Vect a c i b P R := vect s h (by omega) (by omega) (by omega) (by omega) (by omega)
  apply deny (j:=b) s h (by omega) (by omega) (by omega) (by omega) (by omega)
  refine single (P:=R) s (pureY s) t.room (t.zero (by omega) (by omega)) l (by omega) o ?_ ?_ ?_
    t.even ?_ (fun z l u=>(t.q _ (by omega)).mpr (by omega))
  · rw [t.top _ (by omega)];exact ⟨x,by unfold Gone D;omega⟩
  · rw [t.q _ (by omega)];omega
  · intro z p b
    obtain ⟨q,r⟩:=(t.top _ b).mp p
    have :=smallTop s h q b
    have g : 4*a+j≤z:=Nat.le_of_not_gt fun w=>early (z-4*a) (by omega) (by omega)
      (by rwa [show 4*a+(z-4*a)=z by omega])
    unfold Gone D at r;omega
  unfold ys
  rw [Rim.popAdd _ (j:=4*a+k+i+1) (by omega) (by omega),
      pop0 (l:=4*a+k+1) (by
        intro z l u p
        have :=((t.top z (by omega)).mp p).2
        unfold Gone D at this;omega),Nat.zero_add]
  rw [popEq (Q:=P)]
  · exact ev
  intro z l u;rw [t.top _ (by omega)];exact and_iff_left (by unfold Gone D;omega)

#print axioms byRight
#print axioms byBoth

end
end Screen.DuoPass.FifthHigh.ZeroRead
