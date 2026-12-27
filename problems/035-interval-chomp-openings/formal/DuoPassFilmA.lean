import DuoPassFilm
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

theorem Twin.even (h : Twin a i P) (l : 2≤i) (e : i%2=0) :
    pop P (5*a+2) (5*a+i)%2=0 := by
  rw [show 5*a+i=5*a+2+2*((i-2)/2) by omega]
  apply Y.pairedCount
  intro j u;rw [Nat.add_assoc (5*a) 2];exact h _ (by omega) (by omega) (by omega)

namespace Base
variable (s : Bounds a c k m) (h : Base a c k m i P)
include s h

theorem central (l : 1≤j) (u:j≤m) (p : left a j P%2=0) :
    Answer a c P (3*a+j) (3*a+(2*m)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=h.iu
  have e : left a j (clip (5*a+2) P)%2=0 := by
    unfold Middle.left;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact p
  apply h.lift (h.low.cutRight s (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by intro z l b;unfold D;omega) e)
  intro b p l;have :=h.cap b p;unfold D;omega

theorem join (d : GapLaw a c k m) (l : 2≤j) (u : j≤m) (x : left a j P%2=1)
    (y : tail a k j P%2=1) : Answer a c P (3*a+j) (5*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have il:=h.il;have iu:=h.iu;have :=h.ie
  have e : (min i j)%2=0 := by
    by_cases b : i≤j
    · rwa [Nat.min_eq_left b]
    unfold Middle.left at x;rw [popfull (by intro z l u;exact h.head z (by omega) (by omega))] at x
    rw [Nat.min_eq_right (by omega)];omega
  by_cases b : i=2
  · subst i
    have skin : Skin a c k m (clip (5*a+2) P) :=
      ⟨h.low,⟨h.first,by omega⟩,fun z=>h.miss z.1,⟨h.b,by omega⟩⟩
    apply h.lift (skin.join s (FanFifth.forkLaw s) l u ?_ ?_)
    · intro b p l;have :=h.cap b p;unfold D;omega
    · unfold Middle.left;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact x
    unfold Middle.tail;rw [popEq (Q:=P) (by intro z l u;exact and_iff_left (by omega))];exact y
  let R:=duo a c P (3*a+j) (5*a+1)
  have eq (z) (g:4*a<z) : R z ↔ P z ∧ (z<4*a+j ∨ (4*a+k+j<z ∧ z≤5*a) ∨
      (5*a+2≤z ∧ z<5*a+j)) := by
    unfold R duo cut;rw [and_assoc];apply and_congr_right;intro v;unfold D;omega
  by_cases b' : j=2
  · subst j
    have f:Room a c (3*a) R:=kept s.toSize h.room (by omega) (by omega)
    have q(z) (v:z≤a):R (3*a+z) ↔ z≠2:=by
      unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold D;omega
    have one:R (4*a+1):=⟨⟨h.first,by unfold D;omega⟩,by unfold D;omega⟩
    have g(z) (p:R z) (l:4*a+1<z) : (4*a+3≤z ∧ z<4*a+2) ∨ (4*a+k+2<z ∧ z≤5*a):=by
      have :=((eq _ (by omega)).mp p).2;omega
    have y:pop R (4*a+k+2+1) (5*a+1)%2=1 := by
      rw [popEq (Q:=P) (by intro z l u;rw [eq _ (by omega)];exact and_iff_left (by omega))]
      exact y
    refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.b,by unfold D;omega⟩,show Loss a c off R from ?_⟩
    rw [show 4*a+k+2+1=4*a+k+3 by omega,grow _ (by omega)] at y
    by_cases b:R (5*a)
    · rw [bit1 b] at y
      exact Stop.loss s f q one (fun z p=>by by_cases l:4*a+1<z;have :=g _ p l;omega;omega)
        b (by omega)
    rw [bit0 b] at y
    have full(z) (l:3≤z) (u:z≤a):R (3*a+z):=(q _ u).mpr (by omega)
    refine Y.odd s f ((q 0 (by omega)).mpr (by omega)) ((q _ (by omega)).mpr (by omega))
      (mt (q _ (by omega)).mp (by omega)) ?_ one ⟨?_,?_,fun j l v=>full _ (by omega) (by omega)⟩ (by omega)
    · intro z p;by_cases l:4*a+1<z
      · have :=g _ p l;have t:z≠5*a:=by intro w;subst z;exact b p
        omega
      omega
    · intro j l r _;rw [Nat.add_assoc];apply iff_of_true <;> exact full _ (by omega) (by omega)
    intro j l r _;rw [Nat.add_assoc (3*a+k),Nat.add_assoc (3*a) k,Nat.add_assoc (3*a) k]
    apply iff_of_true <;> exact full _ (by omega) (by omega)
  have ml : 4≤min i j := by omega
  refine ⟨h.f.haveAt _ (by omega) (by omega),⟨h.b,by unfold D;omega⟩,
    d (P:=R) (j:=j) (kept s.toSize h.room (by omega) (by omega)) ml (by omega) u e ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro z v;unfold R duo cut D;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))];omega
  · intro z b c;rw [eq _ b];exact ⟨h.head _ b (by omega),by omega⟩
  · rw [eq _ (by omega)]
    intro p
    have :=p.2
    exact h.miss (by rw [show i=min i j by omega];exact p.1)
  · intro z p
    have :=h.cap z p.1.1;by_cases l : 4*a<z
    · have :=((eq z l).mp p).2;omega
    omega
  · rw [popEq (Q:=P) (by intro z l u;rw [eq _ (by omega)];exact and_iff_left (by omega))];exact x
  · rw [popEq (Q:=P) (by intro z l u;rw [eq _ (by omega)];exact and_iff_left (by omega))];exact y
  rw [popEq (Q:=P) (by intro z l u;rw [eq _ (by omega)];exact and_iff_left (by omega))]
  exact Twin.even (fun r l u=>h.twins r l (by omega)) (by omega) e

end Base
end
end Screen.DuoPass.Film
