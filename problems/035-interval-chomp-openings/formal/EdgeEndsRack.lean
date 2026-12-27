import EdgeEndsEmpty
import EdgeFinishCount
namespace EdgeEnds
open Interval Rim EdgePass
open Rim.EdgeFinish
noncomputable section
set_option maxHeartbeats 1000000
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem Below.after (u : Below a c m P) (x : Nat) : Below a c m (cut a c P x) :=
  fun z q => u z q.1

theorem Below.sz (s : Size a c) (u : Below a c m P) : bounded P := by
  have := s.offset; have := s.width
  refine ⟨a+c+1+m,?_⟩
  intro z q; have g := u z q; unfold plain at g; omega

theorem Below.enlarge (u : Below a c m P) (b : m≤t) : Below a c t P := by
  intro z q; rcases u z q with h|⟨l,r⟩
  · exact .inl h
  exact .inr ⟨l,by omega⟩

theorem Below.extend (s : Size a c) (u : Below a c (2*a) P) :
    pop P (a+c+2) (2*a+2)=pop P (a+c+2) (2*a) := by
  have := s.offset; have := s.width
  rw [popAdd _ (show a+c+2≤2*a by omega) (show 2*a≤2*a+2 by omega)]
  rw [pop0 (l:=2*a) (by intro z i _ p; have e := u _ p; unfold plain at e; omega),Nat.add_zero]

theorem exitO (s : Size a c) (u : Shut a c P) (d : Below a c (2*a+2) P)
    (o : O a c P≠0) : ∃ x, low a c x ∧ P x ∧ Clear a c (cut a c P x) := by
  have := s.width; have := s.offset
  by_cases r : P (c+1)
  · refine ⟨c+1,⟨by omega,by omega⟩,r,?_⟩
    intro z q; have h := d z q.1; unfold plain at h ⊢; have g := q.2; unfold D at g; omega
  obtain ⟨x,l,k,p⟩ := popPoint o
  refine ⟨_,⟨l,k⟩,p,?_⟩
  intro z q; rcases d z q.1 with h|⟨i,j⟩
  · exact h
  exact False.elim (r (u _ _ (.inl (by omega)) q.1 (by unfold D; omega)))

theorem takeO (s : Size a c) (u : Shut a c P) (f : Floor a c P) (d : Below a c (2*a+2) P)
    (o : O a c P≠0) (solve : ∀ Q, Shut a c Q → Deck a c Q → N c Q=N c P →
      O a c Q+1=O a c P → edge a Q=edge a P → toe a Q=toe a P → Z a c Q=Z a c P →
      Good a c Q) : Return a c I P := by
  have := s.width; have := s.offset
  obtain ⟨y,⟨l,r⟩,p,q⟩ := exitO s u d o
  exact .inr ⟨_,p,.inr (solve _ (u.after s y) ⟨f.after s (lowerFlag s (by omega) (by omega)),q⟩
    (cPop (by omega) (by omega)) (dPop (by omega) l r p)
    (sameEdge s (by omega) (by unfold rim; omega)) (sameToe s (by omega) (by omega))
    (cPop (by omega) (by omega)))⟩

structure Rack (a c m : Nat) (P : Board) : Prop extends Floor a c P where
  shut : Shut a c P
  zone : Below a c m P
  n : N c P%2=0
  o : O a c P%2=0

theorem rack (s : Size a c) (u : Shut a c P) (d : Floor a c P) (f : AllLow a c P)
    (r : Below a c m P) : Rack a c m P := by
  obtain ⟨n,o⟩ := fullNO s f
  have := s.even; have := s.odd; have := s.width
  exact ⟨d,u,r,by omega,by omega⟩

theorem Rack.high (s : Size a c) (v : Rack a c m P) (l : a≤x) :
    Rack a c m (cut a c P x) := by
  have := s.width; have := s.offset
  refine ⟨v.toFloor.after s (lowerFlag s (by omega) (by omega)),v.shut.after s x,v.zone.after x,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega)]; exact v.n
  rw [stayO s (by omega)]; exact v.o

theorem AllLow.high (s : Size a c) (v : AllLow a c P) (l : a≤x) :
    AllLow a c (cut a c P x) := by
  have := s.offset
  exact fun z r => survives (v z r) (by omega) (by omega)

theorem Rack.out (s : Size a c) (w : Strips a c) (v : Rack a c m P) (d : Clear a c P)
    (h : edge a P=1 ∧ Z a c P%2=1 ∨ (edge a P=0 ∨ edge a P=2) ∧ Z a c P%2=0 ∧ toe a P=0) :
    Good a c P := by
  rcases h with ⟨e,z⟩|⟨e,z,t⟩
  · exact w.three v.shut ⟨v.toFloor,d⟩ v.n v.o e z
  exact fallback s w v.shut ⟨v.toFloor,d⟩ e t v.n v.o z

theorem Rack.oPair (s : Size a c) (w : Strips a c) (v : Rack a c m P) (k : m≤2*a+2)
    (h : edge a P=1 ∧ Z a c P%2=1 ∨ (edge a P=0 ∨ edge a P=2) ∧ Z a c P%2=0 ∧ toe a P=0)
    (l : low a c x) (p : P x) : Return a c I (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨i,j⟩ := l
  have n : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have o : O a c (cut a c P x)+1=O a c P := dPop (by omega) i j p
  have z : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
  have e := sameEdge (P:=P) (x:=x) s (by omega) (by unfold rim; omega)
  have t := sameToe (P:=P) (x:=x) s (by omega) (by omega)
  have n' := v.n; have o' := v.o
  refine takeO s (v.shut.after s x) (v.toFloor.after s (lowerFlag s (by omega) (by omega)))
    ((v.zone.after x).enlarge k) (by omega) ?_
  intro Q u d k' g y m' z'
  exact Rack.out (m:=2*a) s w ⟨d.toFloor,u,fun i b => .inl (d.rangeOK _ b),by omega,by omega⟩
    d.rangeOK (by omega)

theorem Rack.seven (s : Size a c) (w : Strips a c) (v : Rack a c m P)
    (k : m≤2*a+2) (h : edge a P=1) (t : toe a P=0) (z : Z a c P%2=0)
    (o : O a c P≠0) : Return a c I P := by
  have n := v.n; have e := v.o
  refine takeO s v.shut v.toFloor (v.zone.enlarge k) o ?_
  intro Q u d i j g l r
  exact EdgeEnds.seven s w ⟨u,d.rangeOK,(front7 _).mpr d.three,by omega,by omega,
    .inl ⟨maskNormal s d.toFloor (by omega) (by omega),by omega⟩⟩

theorem MinZ.o (s : Size a c) (v : MinZ a c t P) (l : low a c x) :
    MinZ a c t (cut a c P x) := by
  have := s.width; have := s.offset
  have := v.1; have := v.2.1; unfold low at l
  exact v.after s (by omega) (by omega)

theorem takeEight (s : Size a c) (w : Strips a c) (u : Shut a c P) (f : Floor a c P)
    (d : Below a c (2*a+2) P) (mn : MinZ a c t P) (h : edge a P=0 ∨ edge a P=2)
    (n : N c P%2=(t-a-2)%2) (o : O a c P%2=0) (z : Z a c P%2=1)
    (op : O a c P≠0) : Return a c I P := by
  have := s.width; have := s.offset
  obtain ⟨y,⟨l,r⟩,p,q⟩ := exitO s u d op
  have k : N c (cut a c P y)=N c P := cPop (by omega) (by omega)
  have b : O a c (cut a c P y)+1=O a c P := dPop (by omega) l r p
  have g := sameEdge (P:=P) (x:=y) s (by omega) (by unfold rim; omega)
  have j : Z a c (cut a c P y)=Z a c P := cPop (by omega) (by omega)
  exact .inr ⟨_,p,.inr (eight s w ⟨u.after s y,
    ⟨f.after s (lowerFlag s (by omega) (by omega)),q⟩,mn.o s ⟨l,r⟩,by omega,by omega,by omega,by omega⟩)⟩

#print axioms Rack.oPair
#print axioms takeEight
end
end EdgeEnds
