import Tickets
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {u : Nat}

def corner (m u v t : Nat) :=
  ((t+3=m ∨ t+2=m) ∧ u=0 ∧ v=1) ∨ (t+1=m ∧ u=v)

theorem lowMatch (em : m%2=0) (_sz : 4≤m) (l : 0<b) (q : b<m) (p : u≤1) (d : v≤1) :
    ∃ t, route m u v b t := by
  unfold route
  by_cases g : b+2=m ∧ u=0
  · exact ⟨b-2,by omega⟩
  by_cases w : b+1=m ∧ u≠v
  · exact ⟨b,by omega⟩
  exact ⟨b-1,by omega⟩

theorem highMatch (em : m%2=0) (sz : 4≤m) (l : t<m) (p : u≤1) (d : v≤1)
    (n : ¬corner m u v t) : ∃ b, route m u v b t := by
  unfold route; unfold corner at n
  by_cases g : t+3<m
  · exact ⟨t+1,by omega⟩
  by_cases k : t+1=m ∨ u=0
  · exact ⟨m-1,by omega⟩
  exact ⟨m-2,by omega⟩

theorem Pass.pair0 (σ : Pass a c) (s : Params a c r m) (h : Ready a c m P) (v : m≤j) (u : j≤r) :
    Loss a c σ.J (duo a c P (a+0) (a+j)) := by
  have := s.length; have := s.size; have := s.away; have := s.eq
  have z : ∀ x, drop2 a c P 0 j x → x<2*a := by
    intro x p; have := p.1.2; have := p.2; unfold D at *; omega
  have f := makeBook s h (i:=0) (j:=j) (by omega) (by omega) (by omega)
    (fun x p => Nat.lt_of_lt_of_le (z _ p) (by omega))
  apply σ.foot f.toDeck (fun i p => by have := z _ p; omega) _ (Layers.pair0 s h v u)
  have paid := f.paid (by simp only [missing,inBand]; split <;> split <;> omega)
  unfold centers at paid; unfold room; omega

theorem nearB (σ : Pass a c) (s : Params a c r m) (h : Ready a c m P)
    (l : i≤r) : failed a c σ.J P (a+i) := by
  have := s.length; have := s.away; have := s.size
  by_cases k : i=0 ∨ m≤i
  · rcases k with k|k
    · subst i
      exact reply (legalB s h (i:=0) (j:=m) (by omega) (by omega) (by omega))
        (σ.pair0 s h (by omega) (by omega))
    apply reply (legalB s h (j:=0) (by omega) (by omega) (by omega))
    rw [swap]; exact σ.pair0 s h k l
  have z : Flags a m (bit (top a P) (m-3)) (bit (top a P) (m-2)) P := ⟨rfl,rfl⟩
  obtain ⟨t,d⟩ := lowMatch s.em s.size (b:=i) (by omega) (by omega) z.bounds.1 z.bounds.2
  have := d.2.1; have := d.2.2.1
  exact (z.matching σ s h d).fst s h (by omega) (by omega) (by omega)

theorem Flags.regular (σ : Pass a c) (z : Flags a m u v P) (s : Params a c r m) (h : Ready a c m P)
    (l : t<m) (n : ¬corner m u v t) : failed a c σ.J P (a+(r+t)) := by
  have := s.length; have := s.away
  obtain ⟨b,d⟩ := highMatch s.em s.size l z.bounds.1 z.bounds.2 n
  have := d.2.1
  exact (z.matching σ s h d).snd s h (by omega) (by omega) (by omega)
#print axioms nearB
#print axioms Flags.regular
end
end Layers
