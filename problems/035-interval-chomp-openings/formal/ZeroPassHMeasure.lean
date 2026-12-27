import ZeroPassHTrace
namespace Screen.DuoPass.FifthHigh.ZeroRead.Spur
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem measure (s : Bounds a c k m) (e : hs a P%2=0) (a₀ : ¬P (4*a)) :
    (weight a k P m+pop (CrestPass.hole a P) (m+1) (k+1)+1)%2=0 := by
  have :=s.l;have :=s.w;have :=s.offset;have :=s.sum
  have t : CrestPass.hole a P a:=by unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact a₀
  unfold hs at e
  rw [grow _ (by omega),bit1 t,Rim.popAdd _ (j:=m+1) (by omega) (by omega),
    Rim.popAdd _ (l:=m+1) (j:=k+1) (by omega) (by omega)] at e
  unfold weight
  rw [show k+m+1=a by omega];omega

theorem stream (sz : Bounds a c k m) (e : hs a P%2=0)
    (a₀ : ¬P (4*a)) (l : 4≤i) (u : i<m) (g : ¬P (3*a+(k+i)))
    (r : ∀ t,i<t → t≤m → P (3*a+(k+t)))
    (f : ∀ t,1≤t → t≤m-2 → (P (3*a+t) ↔ t≠1 ∧ t≠3))
    (n s : Nat) (b : 3+2*n+3=m)
    (v : (s,pop (CrestPass.hole a P) (m+1) (k+1)) ∈ CrestPass.rim)
    (z : ∀ t,1≤t → t≤m → joint a k P t ∈ glyphs) :
    CrestRead.inside (joint a k P) ⟨true,true,ink P (4*a)⟩ n (header n (joint a k P) s) = 1-i%2 := by
  have :=sz.w;have :=sz.l;have :=sz.sum;have :=sz.offset
  rw [offB.mpr a₀,header]
  apply traceH n (fun j l u=>z j l (by omega)) l g
    (fun j l u=>r j l (by omega)) (fun j l u=>f j l (by omega))
  have t:=enter v (z (3+2*n+3) (by omega) (by omega))
    (by simp only [joint,Nat.add_assoc (3*a) k,onB];exact r _ (by omega) (by omega))
    (z (3+2*n+2) (by omega) (by omega)) (z (3+2*n+1) (by omega) (by omega))
    (by simp only [joint,onB];rw [f _ (by omega) (by omega)];omega)
  rw [whereAt n (by omega) g (fun j l u=>r _ l (by omega))] at t
  have h := measure sz e a₀
  have q : weight a k P m = weight a k P (3+2*n) + gap (joint a k P (3+2*n+1)) +
      gap (joint a k P (3+2*n+2)) + gap (joint a k P (3+2*n+3)) := by
    rw [←b,show 3+2*n+3=3+2*n+1+1+1 by omega,growW,growW,growW]
  rw [show weight a k P (3+2*n)%2 =
    (1+pop (CrestPass.hole a P) (m+1) (k+1)+gap (joint a k P (3+2*n+3))+
      gap (joint a k P (3+2*n+2))+gap (joint a k P (3+2*n+1)))%2 by omega]
  exact t

theorem black (s : Bounds a c k m) (f : Room a c (3*a) P) (q0 : P (3*a))
    (cap : ∀ y,P y → y<4*a) (e : hs a P%2=0)
    (few : pop (CrestPass.hole a P) (m+1) (k+1)≤2)
    (l : 4≤i) (u : i<m) (g : ¬P (3*a+(k+i)))
    (r : ∀ t,i<t → t≤m → P (3*a+(k+t)))
    (run : ∀ t,1≤t → t≤m-2 → (P (3*a+t) ↔ t≠1 ∧ t≠3)) :
    Loss a c off P ↔ i%2=0 := by
  have :=s.w;have :=s.l
  have read:=stream s e (fun p=>Nat.lt_irrefl _ (cap _ p)) l u g r run
  constructor
  · intro p;apply Classical.byContradiction;intro z
    exact Dawn.readFail s.toSize s.e (by omega) f q0 (fun _ p=>Nat.le_of_lt (cap _ p)) few
      (fun n b v d t=>by rw [read _ _ v d t];omega) p
  intro z
  exact readBoard s.toSize s.e (by omega) f q0 (fun _ p=>Nat.le_of_lt (cap _ p)) few
    (fun n b v d t=>by rw [read _ _ v d t];omega)

#print axioms black

end
end Screen.DuoPass.FifthHigh.ZeroRead.Spur
