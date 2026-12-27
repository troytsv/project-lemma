import NearLineMiddleFringeTallLow
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

theorem LiftFour.maskLoss (s:Size a c) (cl:FlexCLaw a c) (wl:WideLaw a c) (ox:OddExit a c)
    (f:LiftFour a c P) (ns:¬Bad a c P) (l:1≤t) (v:t<c-2) (g:1≤y) (h:y<c-2) (b:y≠t)
    (r:∀ z,3*a<z → z<3*a+(c-2) → (P z ↔ z≠3*a+t ∧ z≠3*a+y)) : Loss a c off P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have non:¬Special c (min y t) (max y t):=fun m=>ns (twinBad s (w:=1) (by omega)
    rfl l g v h b (fun z l v=>r _ (by omega) v) m)
  have cnt:=shortTwo (P:=P) (i:=3*a+1) (j:=3*a+(c-2))
    (l:=3*a+min y t) (r:=3*a+max y t) (by omega) (by omega) (by omega)
    (fun z l v=>by rw [r _ (by omega) v];omega)
  apply f.loss s cl (by omega) ns
  intro x j u e
  apply actRow s wl ox f.toCore j u e
  apply Switch.mask j e (q:=1) (l:=min y t) (r:=max y t) (by omega) rfl (by omega)
    (by omega) (guardCut s (by omega) u non)
  intro z d n
  by_cases k:z=3*a
  · exact iff_of_false (fun q=>f.gap (k ▸ q)) (by omega)
  rw [r _ (by omega) (by omega)];omega

theorem tallMark (s:Size a c) (cl:FlexCLaw a c) (wl:WideLaw a c) (ox:OddExit a c)
    {n:Nat} (b:Flag) (pin:on n .p=false) (present:on n b) (lim:atPoint a c b≤3*a)
    (d:cleared n 4 b) : LowDLaw a c (a-4) n t true:=by
  intro P f y g h p
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let M:=cut a c P (3*a+y)
  let Q:=duo a c P (3*a+y) (atPoint a c b)
  have u:Flex a c (a-4) P:=⟨f.toCore,by omega,f.stamp.not .p pin,f.limit⟩
  have nM:¬Bad a c M:=fun j=>badWin s (u.isleMark s (by omega) (by omega)) j p.2
  have q:=f.flag s b (by intro z;subst b;simp [atPoint] at lim;omega) d
  have lifted:LiftFour a c (cut a c P (atPoint a c b)):=⟨⟨q.toCore,by omega,q.stamp.not .p rfl,q.limit⟩,
    q.stamp.not .z rfl,q.stamp.not .y rfl,q.stamp.has .x rfl,q.stamp.not .o rfl,(q.top rfl).mpr rfl⟩
  have l:LiftFour a c Q:=by
    unfold Q;rw [swapped];exact lifted.dropD s (by omega) (by omega)
  have :=(atBound s b).1
  have eq:∀ z,3*a<z → z<3*a+(c-2) → (Q z ↔ M z):=fun z l d=>
    ⟨And.left,fun m=>survives m (by omega) (by omega)⟩
  have w: y≠t:=by have := (f.gap _ (by omega) (by omega)).mp p.1;omega
  apply Hall.done (y:=atPoint a c b) (survives (f.stamp.has _ present) (by omega) (by omega)) _ p.2
  apply l.maskLoss s cl wl ox (noBadAt s eq nM) f.pos f.edge g h w
  intro z l v
  rw [eq _ l v];unfold M cut;rw [f.gap _ l v];unfold D;omega

theorem markZ (s:Size a c) (cl:FlexCLaw a c) (wl:WideLaw a c) (ox:OddExit a c)
    (t:Nat) (_o:Inner c t) : LowDLaw a c (a-4) 5 t true:=
  tallMark s cl wl ox .z rfl rfl (by simp [atPoint]) rfl

theorem markY (s:Size a c) (cl:FlexCLaw a c) (wl:WideLaw a c) (ox:OddExit a c)
    (t:Nat) : LowDLaw a c (a-4) 6 t true:=
  tallMark s cl wl ox .y rfl rfl (by simp [atPoint]) rfl

theorem markX (s:Size a c) (cl:FlexCLaw a c) (wl:WideLaw a c) (ox:OddExit a c)
    (t:Nat) (_o:¬Inner c t) : LowDLaw a c (a-4) 12 t true:=
  tallMark s cl wl ox .o rfl rfl (by simp [atPoint]) rfl

#print axioms markZ
#print axioms markY
#print axioms markX

end
end NearPass.Index
