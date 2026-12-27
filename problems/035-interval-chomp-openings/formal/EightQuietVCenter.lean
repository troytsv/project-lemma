import EightQuietVState
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem slab : ∀ (g:Fin 2) (l:Fin 64) (k:Fin 2) (t:Fin 2),
    (Chain.stable (3+g.val) 0 k.val t.val).testBit (126+128*l.val)=
      (Chain.stable (3+g.val) 1 k.val 0).testBit (127+128*l.val) ∧
    (Chain.stable (3+g.val) 1 k.val t.val).testBit (127+128*l.val)=
      (Chain.stable (3+g.val) 1 k.val 0).testBit (127+128*l.val) := by decide +kernel

theorem dark : ∀ l:Fin 64, ¬Cube.Head.low.testBit (8191+8192*l.val) ∧
     ¬Interval.Eight.Next.lowGate.testBit (8191+8192*l.val) := by decide +kernel

theorem State.noMark (b:State a v u e n P) (hg:g=3∨g=4) :
    ¬Regular.mark a g P := by
  have lo:=b.lo
  have z:=b.row.view lo
  have f:Tower.viewKey 6 (address u n)=8191+8192*(u%64):=by
    rw [Tower.viewKey,address,show Tower.frontBits 6=63 by decide];omega
  rw [f] at z
  have r:View a P (8191+8192*(u%64)) := by
    refine ⟨z.small,?_⟩;intro i h
    rw [z.read _ h,clip,and_iff_left (by unfold cell;split <;>omega)]
  have t:=dark ⟨u%64,by omega⟩
  dsimp only at t
  rcases hg with rfl|rfl
  · rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok lo r,west,
      popfull (fun i _ d=>b.full i (by omega))]
    rintro (⟨h,_⟩|l)
    · omega
    exact t.1 l
  rw [Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read r,
    popfull (fun i _ (d:i<a-16)=>b.full i (by omega))]
  rintro (l|⟨h,_⟩)
  · exact t.2 l
  omega

theorem State.clear (b:State a v u e n P) (h:width v≤y) (_y:y<a) :
    cut a 8 P y=cut a 8 (clip a P) y := by
  funext z;apply propext
  constructor
  · rintro ⟨p,t⟩
    refine ⟨⟨p,?_⟩,t⟩
    by_cases j:z<2*a
    · exact j
    have d:=b.high (i:=z-2*a) (by rwa [show 2*a+(z-2*a)=z by omega])
    unfold width at h;unfold D at t;omega
  exact fun x=>⟨x.1.1,x.2⟩

theorem State.centerAt (b:State a v u e n P) (o:a%2=1) (hg:g=3∨g=4)
    (l:width v≤y) (h:y≤a-7) :
    Loss a 8 (Regular.mark a g) (cut a 8 P y) ↔ center g u (pop P (a+6) (a+y)) := by
  have lo:=b.lo;have d:=b.limits
  have cap:∀ z,cut a 8 P y z→z<2*a-7:=by
    intro z p
    rw [b.clear l (by omega)] at p
    have:=p.1.2;have w:=p.2;unfold D at w;omega
  have eq:Chain.stock a (cut a 8 P y)=pop P (a+6) (a+y):=by
    rw [Chain.stock,Rim.popAdd _ (by omega:a+6≤a+y) (by omega),
      pop0 (fun z (k:a+y≤z) r p=>p.2 (by unfold D;omega)),Nat.add_zero]
    apply popEq;intro i j k;apply and_iff_left;unfold D;omega
  obtain ⟨t,q⟩:=Chain.first a (cut a 8 P y)
  have c:4≤Chain.west a g (cut a 8 P y):=by
    have R:11≤Chain.edge a g:=by unfold Chain.edge;split <;>omega
    rw [Chain.west,Rim.popAdd _ (by decide:6≤11) R]
    by_cases j:y<11
    · have f:=popDrop (Q:=cut a 8 P y) (show 6≤y by omega) j (b.full _ (by omega))
        (by intro z j k;rw [cut];apply and_congr_right;intro _;unfold D;omega)
      rw [popfull (fun i _ j=>b.full i (by omega))] at f;omega
    rw [popfull (fun i _ h=>⟨b.full i (by omega),by unfold D;omega⟩)];omega
  have r:=Chain.major (m:=Tower.viewKey 6 (address u n)) (t:=t) lo hg (b.front.cutAt (Nat.zero_le _))
      (fun i j=>⟨b.full _ (by omega),by unfold D;omega⟩) cap
  have s:∀ t:Fin 2,(Chain.stable g 0 (pop P (a+6) (a+y)%2) t.val).testBit (126+128*(u%64))=
      center g u (pop P (a+6) (a+y)) ∧
      (Chain.stable g 1 (pop P (a+6) (a+y)%2) t.val).testBit (127+128*(u%64))=
      center g u (pop P (a+6) (a+y)) := by
    intro k;have r:=slab ⟨g-3,by omega⟩ ⟨u%64,by omega⟩ ⟨pop P (a+6) (a+y)%2,by omega⟩ k
    dsimp only at r;rw [show 3+(g-3)=g by omega] at r;exact r
  have z:=s ⟨(t-a)%2,by omega⟩;dsimp only at z
  by_cases m:y=a-7
  · have p:(address u n).testBit 0:=by rw [Little.row b.nsize];rfl
    have view:=(b.row.drop lo (by decide:0<20) p).view lo
    rw [Tower.pt,ite_eq_left (by decide),Nat.add_zero,←m,←b.clear l (by omega)] at view
    rw [Chain.major lo hg (b.front.cutAt (Nat.zero_le _)) (fun i j=>⟨b.full _ (by omega),by unfold D;omega⟩) cap view q c,eq,popfull (fun i _ h=>⟨b.full i (by omega),by unfold D;omega⟩),
      show (a-7-6)%2=0 by omega,
      show Tower.viewKey 6 (Tower.fall (address u n) 0)/64=126+128*(u%64) by
        rw [Tower.fall,ite_eq_left (by decide),Tower.viewKey,address,show Tower.frontBits 6=63 by decide];omega,
      z.1]
  have view:View a (cut a 8 P y) (Tower.viewKey 6 (address u n)):=by
    have w:=b.row.view lo
    refine ⟨w.small,?_⟩
    intro i t;rw [w.read _ t,clip,cut]
    apply and_congr_right;intro _;unfold D cell;split <;>omega
  have f:=popDrop (Q:=cut a 8 P y) (show 6≤y by omega) (show y<a-7 by omega) (b.full _ (by omega))
      (by intro z j k;rw [cut];apply and_congr_right;intro _;unfold D;omega)
  rw [popfull (fun i _ j=>b.full i (by omega))] at f
  rw [r view q c,eq,show pop (cut a 8 P y) 6 (a-7)%2=1 by omega,
    show Tower.viewKey 6 (address u n)/64=127+128*(u%64) by
      rw [Tower.viewKey,address,show Tower.frontBits 6=63 by decide];omega,z.2]

end
end Interval.Eight.Little
