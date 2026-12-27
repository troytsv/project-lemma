import GapPassRows
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CoastPass

theorem guard (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (a0 : P (4*a)) (h : ∀ i, 1≤i → i≤n → P (3*a+k+i))
    (v : ¬goodAt a c off P (2*a+(k+n))) (x : Nat) (l : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have g : Room a c (3*a+1) P := by
    refine ⟨f.toReady,?_⟩
    intro y b d
    by_cases w : y<3*a
    · exact f.haveAt y b w
    rwa [show y=3*a by omega]
  by_cases w : x=3*a
  · subst x;exact (zero s.toSize s.e g (by omega)).reject
  by_cases w₀ : x<2*a
  · exact fun y=>g.clear s.toSize (by omega) ⟨x,w₀,y⟩
  have di (j) (u : 1≤j) (t : j≤2) :=
    pairD s.toSize s.e f u (by omega) (by
      intro y b
      have : y=0 ∨ y=1 := by omega
      rcases this with rfl|rfl <;> assumption)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases a₀ : j=0
  · subst j;exact (basePair s.toSize s.e f).reject
  by_cases b : j=n
  · subst j;exact ((basePair s.toSize s.e f).flip (by unfold D;omega)).reject
  by_cases d : j≤2
  · exact (di j (by omega) d).reject
  by_cases y : j<n
  · by_cases w : j%2=0
    · exact (hit0 s f q0 a0 h (by omega) y w).reject
    exact (hit1 s f q0 a0 h (by omega) y (by omega)).reject
  by_cases g : j≤k
  · exact (plain s.toSize s.e f (by omega) g).reject
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
  by_cases p : r≤2
  · rw [←Nat.add_assoc]
    exact ((di r (by omega) p).flip (by unfold D;omega)).reject
  by_cases y : r=n
  · subst r; exact v
  by_cases t : r%2=1
  · exact (hit2 s f q0 a0 h (by omega) (by omega) t).reject
  exact (hit3 s f q0 a0 h (by omega) (by omega) (by omega : r%2=0)).reject

theorem capWord {g : Nat → Joint} (m : Nat) (l : 2≤i) (u : i<3+2*m+3)
    (z : g (3+2*m+3)=notch) (b : g i=pair)
    (f : ∀ j, 1≤j → j<3+2*m+3 → j≠i → g j=first) :
    inside g right m (header m g 13)=1 := by
  rw [header,z]
  by_cases p : 3+2*m+2=i
  · rw [p,b,f _ (by omega) (by omega) (by omega)]
    exact close108 m (fun j x y=>f j x (by omega) (by omega))
  rw [f _ (by omega) (by omega) p]
  by_cases q : 3+2*m+1=i
  · rw [q,b]
    exact close108 m (fun j x y=>f j x (by omega) (by omega))
  rw [f _ (by omega) (by omega) q,show openAt notch first first 13=66 by decide +kernel]
  suffices ∀ r, i≤3+2*r → r≤m → inside g right r 66=1 from this m (by omega) (by omega)
  intro r
  induction r with
  | zero =>
    intro j _
    rw [inside,f 1 (by omega) (by omega) (by omega)]
    by_cases e : i=3
    · subst i;rw [b,f 2 (by omega) (by omega) (by omega)];decide +kernel
    obtain rfl : i=2 := by omega
    rw [b,f 3 (by omega) (by omega) (by omega)];decide +kernel
  | succ r ih =>
    intro j d
    rw [inside]
    have done (y : 3+2*r<i) : inside g right r 341=1 :=
      finish r (.inr (.inr (.inl rfl))) (fun j x v=>f j x (by omega) (by omega))
    by_cases e : 3+2*r+2=i
    · rw [e,b,f _ (by omega) (by omega) (by omega)]
      exact done (by omega)
    rw [f _ (by omega) (by omega) e]
    by_cases w : 3+2*r+1=i
    · rw [w,b]; exact done (by omega)
    rw [f _ (by omega) (by omega) w,show stride first first 66=66 by decide +kernel]
    exact ih (by omega) (by omega)

theorem cap (s : Bounds a c k n) (f : Room a c (3*a) P) (l : 2≤i) (u : i<n)
    (q : ∀ j, j<k → (P (3*a+j) ↔ j≠i)) : ¬goodAt a c off P (2*a+(k+n)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply Answer.reject (y:=2*a+k)
  refine CrestRead.start s.toSize s.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z b;unfold D;omega) ?_
  intro r m h b
  let R := duo a c P (2*a+(k+n)) (2*a+k)
  have q' (j) (v : j≤k) : R (3*a+j) ↔ j<k ∧ j≠i := by
    by_cases t : j=k
    · exact iff_of_false (fun p=>p.2 (by unfold D;omega)) (by omega)
    unfold R duo cut D
    rw [q j (by omega)]
    omega
  have dk : Profile.slot a R k=dark := slotDark.mpr
    ⟨by rw [q' _ (by omega)];omega,fun p=>p.2 (.inl rfl)⟩
  have z : ∀ d, n<d → d<k → Profile.slot a R d=both := by
    intro d t v
    exact slotBoth.mpr ⟨(q' _ (by omega)).mpr (by omega),⟨⟨f.haveAt _ (by omega) (by omega),
      by unfold D;omega⟩,by unfold D;omega⟩⟩
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    refine ⟨⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      (q' 0 (by omega)).mpr (by omega),fun p=>p.1.2 (by unfold D;omega)⟩
  rw [tp,northEntry r h s.w s.l (.inl rfl) z dk (by omega),ite_eq_left rfl]
  unfold R at q'
  apply capWord m l (by omega)
  all_goals
    intros
    simp only [joint,first,pair,notch,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    · rw [q' _ (by omega)];omega
    · exact ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    · exact fun p=>p.2 (by unfold D;omega)
    first | exact fun p=>p.1.2 (by unfold D;omega)
          | exact ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

#print axioms guard
#print axioms cap
end
end Screen.Coast.GapPass
