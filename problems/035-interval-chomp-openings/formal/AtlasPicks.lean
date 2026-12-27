import General

namespace Interval.Picks
open JournalSix

/-- One fixed list, eligible for each nonempty game separately. -/
def Hit (a C : Nat) (L : List Nat) := ∀ c, 0<c → c≤C → winner a c →
  ∃ x, x∈L ∧ forecast a c x

variable {a C D b : Nat} {L : List Nat}

theorem Hit.shrink (u : Hit a C L) (le : D≤C) : Hit a D L :=
  fun c p h => u c p (Nat.le_trans h le)

theorem Hit.drop (u : Hit a C L) (t : Nat) (pos:0<t) (fit:t≤C)
    (win : winner a t) (le : D≤C)
    (sep : ∀ x c, 0<c → c≤D → forecast a t x → ¬forecast a c x) :
    ∃ M, Hit a D M ∧ M.length+1=L.length := by
  obtain ⟨x,h,w⟩ := u t pos fit win
  refine ⟨L.erase x,?_,?_⟩
  · intro c p h' f
    obtain ⟨z,k,r⟩ := u c p (Nat.le_trans h' le) f
    have ne : z≠x := by rintro rfl;exact sep _ _ p h' w r
    exact ⟨z,(List.mem_erase_of_ne ne).mpr k,r⟩
  have hlen := List.length_erase_of_mem h
  have : 0<L.length := List.length_pos_of_mem h
  omega

theorem Hit.join (u : Hit a D L) (x : Nat)
    (good : ∀ c, 0<c → c≤C → D<c → winner a c → forecast a c x) :
    Hit a C (x::L) := by
  intro c p h w
  by_cases small : c≤D
  · obtain ⟨z,k,r⟩ := u c p small w
    exact ⟨z,List.mem_cons_of_mem x k,r⟩
  exact ⟨x,List.mem_cons_self,good c p h (by omega) w⟩

theorem Hit.up (u : ∃ l : List Nat, l.length≤b ∧ Hit a C l) :
    ∃ l : List Nat, l.length≤b+1 ∧ Hit a C l := by
  obtain ⟨l,t,h⟩:=u
  exact ⟨l,by omega,h⟩

theorem evenUpper (e : a%2=0) (w:4*C≤a+3) (sz:C≤2*b+4) :
    ∃ l : List Nat, l.length≤b ∧ Hit a C l := by
  induction b generalizing C with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    intro c p h f;unfold winner at f;omega
  | succ b ih =>
    by_cases s:C≤2*b+4
    · exact Hit.up (ih w s)
    obtain ⟨l,t,h⟩ := ih (C:=2*b+4) (by omega) (by omega)
    let x := if b=0 then 16*a-26 else 15*a-4*(2*b+6)-1
    refine ⟨x::l,by simp only [List.length_cons];omega,h.join x ?_⟩
    intro c p f g v
    unfold winner at v
    unfold forecast x
    split <;> omega

theorem evenLower (e : a%2=0) (w:4*C≤a+3) (u:Hit a C L) (f:2*b+4≤C) :
    b≤L.length := by
  induction b generalizing L C with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    obtain ⟨m,h,g⟩ := u.drop (2*b+6) (by omega) (by omega)
      (by unfold winner;omega) (D:=2*b+4) (by omega) (by
        intro x c p k r y
        unfold forecast at r y
        omega)
    have := ih (by omega) h (by omega)
    omega

theorem oddUpper (e : a%2=1) (wide : 37≤a) (w:4*C≤a+3)
    (sz:C≤8*2^b) : ∃ l : List Nat, l.length≤b+2 ∧ a∈l ∧ Hit a C l := by
  induction b generalizing C with
  | zero =>
    rw [Nat.pow_zero] at sz
    refine ⟨[a,11*a-8],by simp,List.mem_cons_self,?_⟩
    intro c p h g
    unfold winner at g
    by_cases six:c=6
    · exact ⟨_,by exact List.mem_cons_of_mem a List.mem_cons_self,by unfold forecast;omega⟩
    exact ⟨a,List.mem_cons_self,by unfold forecast;omega⟩
  | succ b ih =>
    rw [Nat.pow_succ] at sz
    by_cases s:C≤8*2^b
    · obtain ⟨l,t,g,h⟩:=ih w s;exact ⟨l,by omega,g,h⟩
    obtain ⟨l,t,o,h⟩:=ih (C:=8*2^b) (by omega) (by omega)
    let x := 15*a-16*2^b-6
    refine ⟨x::l,by simp only [List.length_cons];omega,List.mem_cons_of_mem _ o,?_⟩
    intro c p f v
    by_cases g : c≤8*2^b
    · obtain ⟨z,k,r⟩:=h c p g v
      exact ⟨z,List.mem_cons_of_mem _ k,r⟩
    by_cases odd : c%2=1
    · exact ⟨a,List.mem_cons_of_mem _ o,by unfold forecast;omega⟩
    refine ⟨x,List.mem_cons_self,?_⟩
    have : 0<2^b := Nat.pow_pos (by decide)
    unfold winner at v
    unfold forecast x
    omega

theorem oddBase (e:a%2=1) (le:6≤C) (u:Hit a C L) : 2≤L.length := by
  obtain ⟨m,h,g⟩ := u.drop 6 (by decide) le
    (by unfold winner;omega) (D:=1) (by omega) (by
      intro x c p k r y;unfold forecast at r y;omega)
  obtain ⟨x,hx,_⟩ := h 1 (by decide) (by decide) (by unfold winner;omega)
  have := List.length_pos_of_mem hx
  omega

theorem oddLower (e:a%2=1) (w:4*C≤a+3) (u:Hit a C L) (f:8*2^b+2≤C) :
    b+3≤L.length := by
  induction b generalizing C L with
  | zero =>
    rw [Nat.pow_zero] at f
    obtain ⟨m,h,g⟩ := u.drop 10 (by decide) (by omega)
      (by unfold winner;omega) (D:=6) (by omega) (by
        intro x c p k r y;unfold forecast at r y;omega)
    have := oddBase e (by omega) h
    omega
  | succ b ih =>
    rw [Nat.pow_succ] at f
    have : 0<2^b := Nat.pow_pos (by decide)
    obtain ⟨m,h,g⟩ := u.drop (16*2^b+2) (by omega) (by omega)
      (by unfold winner;omega) (D:=8*2^b+2) (by omega) (by
        intro x c p k r y;unfold forecast at r y;omega)
    have := ih (by omega) h (by omega)
    omega

theorem budget (lo:10≤C) (ev:C%2=0) (w:4*C≤a+3) (b:Nat) :
    (∃ l : List Nat, l.length≤b ∧ Hit a C l) ↔
      if a%2=0 then C≤2*b+4 else 2≤b ∧ C≤8*2^(b-2) := by
  split
  · rename_i e
    constructor
    · rintro ⟨l,t,h⟩
      have := evenLower e w h (b:=C/2-2) (by omega)
      omega
    exact evenUpper e w
  have e:a%2=1:=by omega
  constructor
  · rintro ⟨l,t,h⟩
    have := oddBase e (by omega) h
    refine ⟨by omega,?_⟩
    by_cases big:8*2^(b-2)+2≤C
    · have := oddLower e w h big;omega
    omega
  rintro ⟨t,h⟩
  obtain ⟨l,r,_,g⟩ := oddUpper e (by omega) w h
  exact ⟨l,by omega,g⟩

theorem original (law:classification) (lo:10≤C) (ev:C%2=0) (w:4*C≤a+3) (b:Nat) :
    (∃ l:List Nat, l.length≤b ∧ ∀ c, 0<c → c≤C → Wins a c .A (S a c) →
       ∃ x, x∈l ∧ opening a c x) ↔
      if a%2=0 then C≤2*b+4 else 2≤b ∧ C≤8*2^(b-2) := by
  rw [← budget lo ev w]
  constructor
  · rintro ⟨l,t,h⟩
    refine ⟨l,t,?_⟩
    intro c p f g
    have lt:c<a:=by omega
    have e:=law a c p lt (by omega)
    obtain ⟨x,hx,h'⟩:=h c p f ((resultOfList p lt e).mpr g)
    exact ⟨x,hx,(e x).mp h'⟩
  rintro ⟨l,t,h⟩
  refine ⟨l,t,?_⟩
  intro c p f g
  have lt:c<a:=by omega
  have e:=law a c p lt (by omega)
  obtain ⟨x,hx,h'⟩:=h c p f ((resultOfList p lt e).mp g)
  exact ⟨x,hx,(e x).mpr h'⟩

#print axioms budget
#print axioms original
end Interval.Picks

