import NearLineMiddleLowCPlate
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem Plate.hit (s : Size a c) (ll : LowLaw a c) (u : Plate a c l t P)
    (g : 0<l) (r : i<c-2) (p : P (a+i)) (w : i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset
  obtain ⟨v,d,_,e⟩ := u.ready s g
  apply hitLow s ll u.toFrame e (by omega) (lastH s d) d r p (u.low _ (by omega)) v
  have h := u.parity s r; split at h <;> omega

theorem Plate.evenWin (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (u : Plate a c l t P)
    (ev : l%2=0) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := u.lt
  by_cases d : l=0
  · subst l
    refine hh.near u.toFrame ?_ (u.low 0 (by omega)) ?_ u.even (u.ct s)
    · intro z p; have h := u.zone s z p
      by_cases j : 3*a≤z
      · have := u.fourth z j p; omega
      omega
    intro p; have := (u.right _ (by omega) (by omega)).mp p; omega
  obtain ⟨v,_,w,n⟩ := u.ready s (by omega)
  have free := lowQuiet s ll hl u.toFrame (u.low 0 (by omega)) (fun _ => w) n
  apply recursion.mpr
  refine ⟨id,?_⟩
  rintro ⟨x,p,h⟩
  by_cases j : x<a
  · exact free _ j ⟨p,h⟩
  by_cases g : 2*a≤x
  · have r : x<3*a := Nat.lt_of_not_ge (fun e => by have := u.fourth x e p; omega)
    exact nearPair s hh u.toFrame (u.zone s) u.even (u.ct s) g r p v h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤x by omega)
  by_cases z : i<c-2 ∧ (i=0 ∨ (i≤l ∧ i%2=1) ∨ (l<i ∧ i%2=0))
  · exact u.hit s ll (by omega) z.1 p z.2 h
  by_cases k : i≤l
  · exact u.toE (b:=i) s ext p (u.low (i+1) (by omega)) (by omega) (by omega)
      (by omega) (by omega) (by omega) k (by omega) (by omega)
      (by intro t m n o u v; omega) (by omega) h
  by_cases b : i=l+1
  · exact u.toE (b:=l) s ext p (u.low l (by omega)) (by omega) (by omega)
      (by omega) (by omega) ev (by omega) (by omega) (by omega)
      (by intro t m n o u v; omega) (by omega) h
  exact u.toE (b:=l) s ext p (u.low (l+1) (by omega)) (by omega) (by omega)
    (by omega) (by omega) ev (by omega) (by omega) (by omega)
    (by intro t m n o u v; omega) (by omega) h

def firstB (c l : Nat) := c-1+2*(l/2)

theorem entry (s : Size a c) (u : Zone a c P) (lt : l<c-2) (q : l≠1 ∨ P (3*a)) :
    let j := firstB c l
    let Q := duo a c P (2*a+l) (a+j)
    Plate a c l j Q ∧ (∀ i, i<a → (Q (a+i) ↔ i≠j)) ∧
      (l%2=1 → Q (3*a+(l-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  intro j Q
  have t : j=c-1+2*(l/2) := rfl
  have b : ∀ i, i<a → (Q (a+i) ↔ i≠j) := by
    intro i r; unfold Q; rw [duoBefore (by omega) (by omega)]
    exact ⟨by omega,fun d => ⟨u.C _ (by omega) (by omega),by omega,by omega⟩⟩
  have n : above a Q+1=2*a-a := by
    apply cutCount (x:=a+j) (by omega) (by omega)
    intro i v w
    rw [←Nat.add_sub_of_le v,b _ (by omega)]; omega
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),lt,by omega,by omega,by omega,
    fun i r => (b i (by omega)).mpr (by omega),?_,by omega,?_,?_⟩,b,?_⟩
  · intro i l r; unfold k at l
    rw [←Nat.add_sub_of_le (by omega : a≤i),b _ (by omega)]; omega
  · intro i v w
    unfold Q; rw [duoEq]; unfold D
    refine ⟨by omega,fun g => ⟨u.C _ (by omega) (by omega),by omega⟩⟩
  · intro i v w; unfold Q duo cut D at w; omega
  intro g; unfold Q; rw [duoEq]; unfold D
  refine ⟨?_,by omega⟩
  by_cases h : l=1
  · rw [show 3*a+(l-1)=3*a by omega]; exact q.resolve_left (by omega)
  exact u.fourth _ (by omega) (by omega)

theorem evenLowC (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) : EvenLowC a c := by
  intro P i v l e
  have := s.width; have := s.offset
  rw [Nat.add_assoc a (c-1)]
  exact ⟨survives (v.C _ (by omega) (by omega)) (by omega) (by omega),
    (entry s v l (.inl (by omega))).1.evenWin s ll hl hh ext e⟩

#print axioms evenLowC

end
end NearPass.LowC
