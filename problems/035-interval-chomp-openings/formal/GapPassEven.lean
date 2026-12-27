import GapPassV
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open DuoPass DuoPass.Y

theorem punchedBase (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2)) (top : ∀ z, P z → z≤4*a)
    (p : Punched a k n P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l
  refine twoParity s f q0 q1 q2 top (Punched.parity s p) ?_
  obtain ⟨W,w,j,l,u,_,h⟩:=p
  apply CrestPass.maxTwo (i:=j) (j:=j)
  intro z v r p
  apply Classical.byContradiction;intro b
  exact p ((h _ (by omega) (by omega)).mpr ⟨w.mid _ (by omega) (by omega),by omega⟩)

theorem _root_.Screen.DuoPass.Y.even (s : Bounds a c k m) (n : NoY a c k m) : EvenY a c k m := by
  have :=s.sum;have :=s.offset;have :=s.l
  constructor
  · intro P f q0 q1 q2 t p c o
    refine lifting s t f q0 (n.smooth (shorten f) ⟨q0,by omega⟩ (fun q=>q1 q.1)
      (fun q=>q2 q.1) (fun _ q=>q.2) (copyPairs s p clip) (copyCovers s c clip)) o ?_ ?_
    · intro R g h d
      exact EdgeFifth.pairedNorth s g ((d _ (by omega)).mpr q0)
        (fun q=>q1 ((d _ (by omega)).mp q)) (fun q=>q2 ((d _ (by omega)).mp q)) h (copyPairs s p d)
    intro R g h d
    exact crestV s n g h ((d _ (by omega)).mpr q0) (fun q=>q2 ((d _ (by omega)).mp q))
      (.inr ⟨copyPairs s p d,fun q=>q1 ((d _ (by omega)).mp q)⟩)
  intro P f q0 q1 q2 t p o
  refine lifting s t f q0 (punchedBase s (shorten f) ⟨q0,by omega⟩ ⟨q1,by omega⟩
    (fun q=>q2 q.1) (fun _ q=>q.2) (copyPunched p (fun _ _ _=>clip _ (by omega)))) o ?_ ?_
  · intro R g h d j l r e
    obtain ⟨i,l',r',q⟩:=e
    exact north s g ((d _ (by omega)).mpr q0) ((d _ (by omega)).mpr q1)
      (fun q=>q2 ((d _ (by omega)).mp q)) j l r ⟨i,l',by omega,q⟩
  intro R g h d
  exact crestV s n g h ((d _ (by omega)).mpr q0) (fun q=>q2 ((d _ (by omega)).mp q))
    (.inl ⟨copyPunched p (fun _ _ _=>d _ (by omega)),(d _ (by omega)).mpr q1⟩)
#print axioms Screen.DuoPass.Y.even
end
end Screen.Coast.GapPass
