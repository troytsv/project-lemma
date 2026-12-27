import FanPassPairs
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
variable {j b : Nat}
def highs (a c : Nat) (P : Board) : Board := fun i => P (2*a+1-c+i)

theorem rail.change (s : Size a c) (h : rail c j P) (e : ∀ z, j≤z → z<c-2 → (Q z ↔ P z)) :
    rail c j Q := by
  have := s.offset;have := s.even
  rcases h with ⟨rfl,h⟩|⟨rfl,h,n⟩|⟨rfl,r,z,l,d,b,k,g,f,m,h⟩
  · left;refine ⟨rfl,?_⟩
    intro t l b k
    rw [e _ l b,e _ (by omega) (by omega),h _ l b k]
  · right;left
    refine ⟨rfl,?_,fun p => n ((e _ (by omega) (by omega)).mp p)⟩
    intro i j v;have w := h _ _ v;unfold Adj at v
    rw [e _ (by omega) (by omega),e _ (by omega) (by omega),w]
  right;right
  refine ⟨rfl,r,z,l,d,b,k,(e _ l (by omega)).mpr g,(e _ (by omega) b).mpr f,
    fun t u v p => m t u v ((e _ (by omega) v).mp p),?_⟩
  intro t l b k
  have w := h t l b k;unfold holes at *
  rw [e _ l b,e _ (by omega) (by omega),w]

theorem rail.suffix (s : Size a c) (h : rail c j P) (l : 4≤i) (_k : i<c-2)
    (e : i%2=0) (odd : pop P i (c-2)%2=1) :
    ∃ v, i≤v ∧ v<c-2 ∧ v%2=0 ∧ P v ∧ ∀ t, v<t → t<c-2 → ¬P t := by
  have := s.offset;have := s.even
  have bad (Q : Board) (w : aligned c Q) (u : ∀ z, i≤z → z<c-2 → (P z ↔ Q z)) : False := by
    rw [popEq u] at odd
    have t : Kept Q (Adj i (c-2)) := by
      rintro y _ ⟨m,rfl,n,p⟩; exact w _ (by omega) (by omega) (by omega)
    have := evenBlock (by omega) t;omega
  rcases h with ⟨rfl,h⟩|⟨rfl,h,n⟩|⟨rfl,r,z,d,u,b,f,g,p,m,h⟩
  · exact False.elim (bad _ h (by intros;rfl))
  · obtain ⟨v,t,y,p,m⟩ := Gap.popmax (P:=P) (l:=i) (r:=c-2) (by omega)
    have ne : v≠c-3 := fun r => n (r ▸ p)
    refine ⟨v,t,y,?_,p,m⟩
    by_cases e : v%2=0
    · exact e
    exact False.elim (m (v+1) (by omega) (by omega) ((h _ _ ⟨by omega,rfl,by omega,by omega⟩).mp p))
  by_cases v : i≤z
  · exact ⟨z,v,b,f,p,m⟩
  exact False.elim (bad _ h (fun y _ _ => ⟨fun q => ⟨q,by omega⟩,fun q => q.1⟩))

theorem crossing (s : Size a c) (h : rail c j (highs a c P)) (l : 4≤i)
    (e : i%2=0) (f : far a c i P%2=1) :
    ∃ v, last a c i P v ∧ v%2=0 := by
  have := s.offset;have := s.width
  have k : i<c-2 := by
    by_cases d : i<c-2
    · exact d
    unfold far at f;rw [pop0 (by intros;omega)] at f;omega
  have eq : far a c i P=pop (highs a c P) i (c-2) := by
    unfold far
    rw [show 2*a-1=2*a+1-c+(c-2) by omega]
    exact transPop _ _ _ (by intros;rfl)
  obtain ⟨v,g,b,o,w,d⟩ := h.suffix s l k e (eq ▸ f)
  exact ⟨v,⟨g,b,w,d⟩,o⟩
#print axioms crossing
end
end Rim.Fans
