import FanPassSix
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
variable {l b r j : Nat}
def holes (P : Board) (x y : Nat) : Board := fun z => P z ∧ z≠x ∧ z≠y

theorem adjacent (k : Kept P (Adj l b)) (e : l%2=b%2) (p : P x) (u : l≤x) (v : x<b) :
    ∃ y, P y ∧ l≤y ∧ y<b ∧ y≠x ∧ Kept (holes P x y) (Adj l b) := by
  obtain ⟨z,w,h,f⟩ := block ⟨u,v⟩ e
  have m := k _ _ h
  unfold Adj at h
  have both : P z ∧ P w := by rcases f with rfl|rfl <;> simp_all
  have aux (y) (rel : y=z ∧ x=w ∨ y=w ∧ x=z) : Kept (holes P x y) (Adj l b) := by
    intro i j t
    unfold holes;rw [k _ _ t]
    unfold Adj at t
    exact and_congr_right fun _ => by omega
  rcases f with rfl|rfl
  · exact ⟨w,both.2,by omega,by omega,by omega,aux _ (.inr ⟨rfl,rfl⟩)⟩
  exact ⟨z,both.1,by omega,by omega,by omega,aux _ (.inl ⟨rfl,rfl⟩)⟩

def rail (c j : Nat) (H : Board) :=
  (j=4 ∧ aligned c H) ∨
  (j=1 ∧ Kept H (Adj 1 (c-3)) ∧ ¬H (c-3)) ∨
  j=4 ∧ ∃ r z, 4≤r ∧ r<z ∧ z<c-2 ∧ z%2=0 ∧ H r ∧ H z ∧
    (∀ t, z<t → t<c-2 → ¬H t) ∧ aligned c (holes H r z)

theorem rail.get (s : Size a c) (h : highPairs c P) : ∃ j, rail c j P := by
  have := s.even;have := s.offset
  rcases h with h|⟨p,h⟩|h
  · exact ⟨4,.inl ⟨rfl,h⟩⟩
  · exact ⟨1,.inr (.inl ⟨rfl,by rintro i _ ⟨l,rfl,k,o⟩;exact p _ l (by omega) o,h⟩)⟩
  exact ⟨4,.inr (.inr ⟨rfl,h⟩)⟩

theorem alignKept (s : Size a c) : aligned c P ↔ Kept P (Adj 4 (c-2)) := by
  have := s.even;have := s.offset
  exact ⟨by rintro h i _ ⟨l,rfl,k,o⟩;exact h _ l (by omega) o,
    fun h i l k o => h _ _ ⟨l,rfl,by omega,o⟩⟩

theorem rail.pairUp (s : Size a c) (h : rail c j P) (p : P x) (u : j≤x) (v : x<c-2) :
    ∃ y, P y ∧ j≤y ∧ y<c-2 ∧ y≠x ∧ rail c j (holes P x y) := by
  have := s.even;have := s.offset
  rcases h with ⟨rfl,h⟩|⟨rfl,h,n⟩|⟨rfl,r,z,l,d,b,e,g,f,m,h⟩
  · obtain ⟨y,k,a,b,c0,t⟩ := adjacent ((alignKept s).mp h) (by omega) p u v
    exact ⟨y,k,a,b,c0,.inl ⟨rfl,(alignKept s).mpr t⟩⟩
  · have ne : x≠c-3 := fun e => n (e ▸ p)
    obtain ⟨y,k,a,b,c0,t⟩ := adjacent h (by omega) p u (by omega)
    exact ⟨y,k,a,by omega,c0,.inr (.inl ⟨rfl,t,fun f => n f.1⟩)⟩
  by_cases xr : x=r
  · subst x;exact ⟨z,f,by omega,b,by omega,.inl ⟨rfl,h⟩⟩
  by_cases xz : x=z
  · subst x
    have eq : holes P z r=holes P r z := by funext t;unfold holes;rw [and_comm (a:=t≠z)]
    exact ⟨r,g,l,by omega,by omega,.inl ⟨rfl,eq.symm ▸ h⟩⟩
  obtain ⟨y,k,i,j,c0,t⟩ := adjacent ((alignKept s).mp h) (by omega) ⟨p,xr,xz⟩ u v
  have eq : holes (holes P x y) r z=holes (holes P r z) x y := by
    funext t;unfold holes;rw [and_assoc,and_assoc (a:=P t) (b:=t≠r ∧ t≠z),and_comm (a:=t≠x ∧ t≠y)]
  exact ⟨y,k.1,i,j,c0,.inr (.inr ⟨rfl,r,z,l,d,b,e,⟨g,Ne.symm xr,Ne.symm k.2.1⟩,
    ⟨f,Ne.symm xz,Ne.symm k.2.2⟩,fun _ a b d => m _ a b d.1,eq.symm ▸ (alignKept s).mpr t⟩)⟩

theorem rail.even (s : Size a c) (h : rail c j P) : pop P j (c-2)%2=0 := by
  have := s.offset;have := s.even
  rcases h with ⟨rfl,h⟩|⟨rfl,h,n⟩|⟨rfl,r,z,l,d,b,e,g,f,m,h⟩
  · exact evenBlock (by omega) ((alignKept s).mp h)
  · rw [popAdd _ (j:=c-3) (by omega) (by omega),pop0 (l:=c-3) (by
      intro v a b p;exact n ((show v=c-3 by omega) ▸ p)),Nat.add_zero]
    exact evenBlock (by omega) h
  have ee := evenBlock (by omega) ((alignKept s).mp h)
  have u := popDrop (P:=P) (Q:=fun y => P y ∧ y≠r) l (show r<c-2 by omega) g (by intros;rfl)
  have v := popDrop (P:=fun y => P y ∧ y≠r) (Q:=holes P r z)
    (show 4≤z by omega) b ⟨f,by omega⟩ (by intros;exact and_assoc.symm)
  omega
end
end Rim.Fans
