import TwoGaps
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def drop2 (a c : Nat) (P : Board) (i j : Nat) := duo a c P (a+i) (a+j)
def played (a c : Nat) (σ : Pass a c) (P : Board) (i j : Nat) := Loss a c σ.J (drop2 a c P i j)

theorem legalB (s : Params a c r m) (h : Ready a c m P) (u : i<a) (v : j<a) (d : i≠j) :
    cut a c P (a+i) (a+j) :=
  ⟨h.get (by have := s.size; omega),by unfold D; omega⟩

theorem played.fst {σ : Pass a c} (z : played a c σ P i j) (s : Params a c r m) (h : Ready a c m P)
    (u : i<a) (v : j<a) (d : i≠j) : failed a c σ.J P (a+i) :=
  reply (legalB s h u v d) z

theorem played.snd {σ : Pass a c} (z : played a c σ P i j) (s : Params a c r m) (h : Ready a c m P)
    (u : i<a) (v : j<a) (d : i≠j) : failed a c σ.J P (a+j) := by
  apply reply (legalB s h v u (Ne.symm d))
  rw [swap]; exact z

theorem makeBook (s : Params a c r m) (h : Ready a c m P)
    (u : i<a) (v : j<a) (d : i≠j)
    (k : ∀ x, drop2 a c P i j x → x<2*a+r) :
    Book a c r m [i,j] (drop2 a c P i j) := by
  have := s.size; have := s.a0
  have e : totalB a P=a := by rw [totalB,popfull (P:=T a P) (fun _ _ g => h.get (by omega)),Nat.sub_zero]
  have := cutCount i c u (show T a P i from h.get (by omega))
  have := cutCount j c v (show T a (cut a c P (a+i)) j from legalB s h u v d)
  refine ⟨⟨⟨⟨s,k,?_⟩,?_⟩,by unfold drop2 duo; omega⟩,by simp [d],?_⟩
  · intro y p x o
    exact ⟨⟨readyClosed h y p.1.1 x o,fun e => p.1.2 (D.trans e o)⟩,fun e => p.2 (D.trans e o)⟩
  · intro y p; exact ⟨⟨h.get (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  intro y b
  have t : T a P y := h.get (by omega)
  rw [drop2,Tpair u v b,and_iff_right t]; simp

theorem shortFall (s : Params a c r m) (h : Ready a c m P)
    (u : 0<b) (v : b<m) (d : t≤b) :
    Line a c r m b t (drop2 a c P b (r+t)) ∧
    ∀ i, top a (drop2 a c P b (r+t)) i ↔ top a P i ∧ i<b := by
  have := s.length; have := s.away; have := s.cm
  refine ⟨⟨makeBook s h (by omega) (by omega) (by omega) ?_,u,by omega,by omega⟩,?_⟩
  · intro x p; have := p.1.2; have := p.2; unfold D at *; omega
  intro i
  refine ⟨fun p => ⟨p.1.1,?_⟩,fun p => ⟨⟨p.1,?_⟩,?_⟩⟩
  · have := p.1.2; have := p.2; unfold D at *; omega
  all_goals have := p.2; unfold D; omega

theorem ceilNum (u : b≤a) (g : ∀ i, top a Q i ↔ top a P i ∧ i<b) :
    num a Q=pop (top a P) 0 b := by
  rw [subTop u (fun i p => ((g i).mp p).2)]
  exact popEq (fun i _ k => by rw [g,and_iff_left k])

theorem prefixAt (h : Ready a c m P) (v : b≤m-3) :
    pop (top a P) 0 b=b := by
  rw [popfull (P:=top a P) (fun _ _ k => h.get (by omega)),Nat.sub_zero]
end
end Layers
