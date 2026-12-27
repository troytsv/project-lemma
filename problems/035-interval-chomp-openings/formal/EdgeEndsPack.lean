import EdgeEndsRack
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

structure Pack (a c m : Nat) (P : Board) : Prop extends Rack a c m P where
  even : pop P (a+c+2) m%2=0

theorem Pack.pair (s : Size a c) (v : Pack a c m P) (k : m≤2*a+2)
    (l : a+c+2≤x) (r : x<m) (p : P x) (back : ∀ Q, Pack a c m Q →
      edge a Q=edge a P → toe a Q=toe a P → Z a c Q=Z a c P →
      (∀ z, z<a+c+2 → (Q z ↔ P z)) → I Q) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨y,i,j,t,e⟩ := popOther l r p v.even
  have q : cut a c P x y := survives t e (by omega)
  have a1 : pop (cut a c P x) (a+c+2) m+1=pop P (a+c+2) m := dPop (by omega) l r p
  have a2 : pop (duo a c P x y) (a+c+2) m+1=pop (cut a c P x) (a+c+2) m := dPop (by omega) i j q
  have e0 := v.even
  obtain ⟨h,t'⟩ := sameHeads (P:=P) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)
  have same : ∀ z, z<a+c+2 → (duo a c P x y z ↔ P z) := by
    intro z g; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  refine .inr ⟨_,q,.inl (back (duo a c P x y) ⟨(v.toRack.high s (by omega)).high s (by omega),by omega⟩ h t' ?_ same)⟩
  exact popEq (fun z _ b => same z (by omega))

theorem Pack.step (s : Size a c) (v : Pack a c m P) (l : a≤x) (r : x<a+c+2)
    (h : m≤x+a) : Pack a c m (cut a c P x) := by
  refine ⟨v.toRack.high s l,?_⟩
  rw [cPop h (.inl r)]; exact v.even

theorem AllLow.nonzero (s : Size a c) (v : AllLow a c P) : O a c P≠0 := by
  have := s.width; have := s.offset
  exact fun z => popVoid z (Nat.le_refl _) (by omega) (v _ (by omega))

theorem Rack.clearOfNoO (s : Size a c) (v : Rack a c m P) (k : m≤2*a+2) (o : O a c P=0) :
    Clear a c P := by
  have := s.width; have := s.offset
  intro z q; rcases v.zone z q with e|⟨l,r⟩
  · exact e
  exact False.elim (popVoid o (Nat.le_refl _) (by omega)
    (v.shut _ _ (.inl (by omega)) q (by unfold D; omega)))

theorem preserveMin (s : Size a c) (mn : MinZ a c t P) (u : a≤x) (e : x≠t) :
    MinZ a c t (cut a c P x) := by
  have := s.width; have := s.offset; have := mn.2.1
  exact mn.after s (by omega) e

theorem holdA (s : Size a c) (mn : MinZ a c t P) (l : 3≤x) (r : x<c+1)
    (z : Z a c (cut a c P x)%2=1) : MinZ a c t (cut a c P x) := by
  have := s.width; have := s.offset; have := mn.2.1; have := mn.1
  obtain ⟨y,i,j,q⟩ := popPoint (show Z a c (cut a c P x)≠0 by omega)
  have h := q.2; unfold D at h
  have ty : t≤y := Nat.le_of_not_gt (fun d => mn.2.2.2 y i d q.1)
  exact mn.after s (by omega) (by omega)

theorem clearZ (s : Size a c) (u : Z a c P=0) : toe a P=0 := by
  have := s.offset
  exact bit0 (popVoid u (by omega) (by omega))

theorem Rack.attackA (s : Size a c) (w : Strips a c) (v : Rack a c m P)
    (hi : m≤2*a+2) (h : edge a P=0 ∨ edge a P=2) (mn : MinZ a c t P)
    (e : t%2=0) (op : O a c P≠0) (l : 3≤x) (r : x<c+1) (p : P x)
    (safe : ¬mark a c (cut a c P x)) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset; have := s.odd; have := mn.1
  have z := mustZ s v.toFloor v.n l (by omega) p safe
  have n := nStep s l r p
  have o : O a c (cut a c P x)=O a c P := cPop (by omega) (by omega)
  have b := sameEdge (P:=P) (x:=x) s (by omega) (by unfold rim; omega)
  have := v.n; have := v.o
  exact takeEight s w (v.shut.after s x) (v.toFloor.after s (lowerFlag s l (by omega)))
    ((v.zone.after x).enlarge hi) (holdA s mn l r z) (by omega) (by omega) (by omega) z (by omega)

#print axioms Pack.pair
#print axioms Rack.attackA
end
end EdgeEnds
