import ZeroPassHLast
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Station.three (s : Bounds a c k m) (p : Station a c k m i P)
    (o : i%2=1) (l : 2≤t) (u : t<a) (d : t≠3) (g : P (3*a+t))
    (x : k+i<t → (t-k)%2=1) : Answer a c P (3*a+t) (3*a+3) := by
  have :=s.l;have :=s.w
  obtain ⟨f,q,cap,ev,tip⟩:=p.after s (by omega) u d g
  refine ⟨g,⟨p.base _ (by omega),by unfold D;omega⟩,
    tipOnly (i:=t) s f ((q 0 (by omega)).mpr ⟨p.q0,by omega⟩)
      ((q 1 (by omega)).mpr ⟨p.q1 s,by omega⟩) (tip.mpr ⟨o,by omega⟩)
      ?_ (ev.trans o) cap (p.close s o l u d g x)⟩
  have :=s.sum;have :=s.offset
  exact fun j v w d=>(q _ (by omega)).mpr ⟨p.base _ w,by omega⟩

theorem Station.one (s : Bounds a c k m) (p : Station a c k m i P)
    (o : i%2=1) : Answer a c P (3*a+1) (2*a+(m-1)) := by
  have :=s.e;have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=s.odd;have :=p.hi
  let R:=cut a c P (3*a+1)
  have f : Room a c (3*a) R :=
    ⟨p.f.toReady.keep s.toSize (by omega),fun z l v=>⟨p.f.haveAt z l v,by unfold D;omega⟩⟩
  refine ⟨p.q1 s,Dawn.down s f ⟨p.q0,by unfold D;omega⟩ (fun z=>z.2 (.inl rfl)) ?_
    (fun j l u=>⟨p.base j (by omega),by unfold D;omega⟩)
    ⟨p.run _ (by omega) (by omega),by unfold D;omega⟩ ?_⟩
  · exact iff_of_true ⟨p.base _ (by omega),by unfold D;omega⟩
      ⟨p.base _ (by omega),by unfold D;omega⟩
  intro j q w; have :=p.cap _ q.1 w;have :=q.2;unfold D at this;omega

theorem Station.highEven (s : Bounds a c k m) (p : Station a c k m i P)
    (o : i%2=1) (l : i<j) (u : j≤m) (e : j%2=0) :
    Answer a c P (3*a+(k+j)) (4*a+1) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.lo
  have g:=p.run j l u
  have q:=p.tip.mpr o
  let R:=duo a c P (3*a+(k+j)) (4*a+1)
  refine ⟨g,⟨q,by unfold D;omega⟩,evenH (P:=R) s
    ⟨holdDuo s p.f (by omega) (by omega),by omega,u,fun z=>z.1.2 (.inl rfl),
    fun t h b=>⟨⟨p.run _ (by omega) b,by unfold D;omega⟩,by unfold D;omega⟩,
    fun t b=>⟨⟨p.base _ b,by unfold D;omega⟩,by unfold D;omega⟩,
    iff_of_false (fun z=>z.2 (.inl rfl)) (by omega),fun _ v=>p.cap _ v.1.1,?_,?_⟩ e⟩
  · unfold R duo;rw [extra (by omega)]
    have h:=p.e;unfold hs at h ⊢
    rw [←Narrow.toggle (by omega) (by omega) g c];omega
  suffices pop R (4*a+3) (5*a)=pop P (4*a+3) (5*a) by rw [this];exact p.high
  apply popEq;intro z b v
  exact ⟨fun g=>g.1.1,fun g=>by have :=p.cap z g (by omega);exact ⟨⟨g,by unfold D;omega⟩,by unfold D;omega⟩⟩

#print axioms Station.three
#print axioms Station.one
#print axioms Station.highEven

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
