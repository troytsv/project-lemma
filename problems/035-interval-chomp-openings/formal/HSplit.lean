import HParity
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

/-- A losing parity mismatch on two singletons leaves an ordinary isolate
    or a lone Z. -/
theorem oneEach (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (l : first a r P b) (u : topEnd a r P j)
    (f : (bot a P+b+j+r)%2=1)
    (el : ∀ i, i<r → T a P i → i=b)
    (eu : ∀ i, r≤i → i<a → T a P i → i=j) :
    ∃ x, x<a ∧ P x ∧ ¬triple a (cut a c P x) ∧
      ∀ i, i<a → (T a (cut a c P x) i ↔ T a P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have bh := l.1; have jh := u.2.1; have jr := u.1
  have sep := s.separate _ bh l.2.1 _ jr jh u.2.2.1
  by_cases h : ∃ x, P x ∧ b<x ∧ x+r≤j
  · obtain ⟨x,p,k,v⟩ := h
    refine ⟨x,by omega,p,mt (sameGuard g (.inl (by omega))).mp m,?_⟩
    intro i bound
    refine ⟨fun t=>t.1,fun t=>⟨t,?_⟩⟩
    rw [g.compare (by omega) bound]
    by_cases h : i<r
    · have := el i h t; omega
    have := eu i (by omega) bound t; omega
  have left : pop P 0 (b+1)=b+1 := by
    rw [popfull (by
      intro z k w; exact force g s.row l.2.1 (by omega) (by omega) (by omega)
        (by omega) (by omega)),Nat.sub_zero]
  have mid : pop P (b+1) (j-r+1)=0 := pop0 (by
    intro z k w p; exact h ⟨_,p,by omega,by omega⟩)
  have right : pop P (j-r+1) d=d-(j-r+1) := popfull (by
    intro z k w; exact force g s.row u.2.2.1 jh (by omega) (by omega)
      (by omega) (by omega))
  have k : pop P 0 d=b+1+(d-(j-r+1)) := by
    rw [Gap.add P (j:=b+1) (by omega) (by omega),
      Gap.add P (l:=b+1) (j:=j-r+1) (by omega) (by omega),left,mid,right,Nat.zero_add]
  have := takeEnd g s m (by omega)
  exact ⟨a-1,by omega,this⟩

theorem two (g : Frame a c r d) (s : Wings a c r d P) (m : ¬triple a P)
    (l : low a r P%2=1) (u : high a r P%2=1) (n : ¬finalOdd a r P) : gives a c r P := by
  obtain ⟨b,y⟩ := firstOf (show low a r P≠0 by omega)
  obtain ⟨j,jr,jh,q,last⟩ := Gap.popmax (show high a r P≠0 by omega)
  have v : topEnd a r P j := ⟨jr,jh,q,last⟩
  have sep := s.separate b y.1 y.2.1 j jr jh q
  have bh := y.1
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have f : (bot a P+b+j+r)%2=1 := by
    have : (bot a P+b+j+r)%2≠0 := fun p => n ⟨l,u,b,j,y,v,p⟩
    omega
  suffices w : ∃ x, x<a ∧ P x ∧ ¬triple a (cut a c P x) ∧
      T a (cut a c P x) b ∧ T a (cut a c P x) j ∧
      low a r (cut a c P x)%2=1 ∧ high a r (cut a c P x)%2=1 by
    obtain ⟨x,h,p,z,q1,q2,t1,t2⟩ := w
    have := bd h p c
    exact ⟨x,p,z,.inr ⟨t1,t2,b,j,⟨bh,q1,fun i k w => y.2.2 i k w.1⟩,
      ⟨jr,jh,q2,fun i k e w => last i k e w.1⟩,by omega⟩⟩
  by_cases e : ∃ i, b<i ∧ i<r ∧ T a P i
  · obtain ⟨i,k,h,p⟩ := e
    have f := s.separate i h p j jr jh q
    have a1 := force (x:=b+1) g s.row p (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have eq : low a r (cut a c P (b+1))=1 := by
      refine popSingle (Nat.zero_le b) bh ((hitLow g.toRange (by omega) bh).mpr
        ⟨y.2.1,by omega⟩) ?_
      intro t _ e w
      have := y.le w.1; have := (hitLow g.toRange (by omega) e).mp w; omega
    have hi (z) (k' : r≤z) (h' : z<a) :
        T a (cut a c P (b+1)) z ↔ T a P z := by
      rw [hitHigh g.toRange (by omega) (by omega) k' h']
      exact ⟨fun t=>t.1,fun t=>⟨t,by have := s.separate i h p z k' h' t; omega⟩⟩
    have := show high a r (cut a c P (b+1))=high a r P from popEq hi
    exact ⟨_,by show b+1<a; omega,a1,mt (sameGuard g (.inl (by omega))).mp m,
      (hitLow g.toRange (by omega) bh).mpr ⟨y.2.1,by omega⟩,(hi j jr jh).mpr q,by omega,by omega⟩
  by_cases a1 : ∃ i, r≤i ∧ i<j ∧ T a P i
  · obtain ⟨i,k,h,p⟩ := a1
    have f := s.separate b bh y.2.1 i k (by omega) p
    have a2 := force (x:=j-r) g s.row p (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have keep := (hitHigh (x:=j-r) g.toRange (by omega) (by omega) jr jh).mpr
      (show T a P j ∧ _ from ⟨q,by omega⟩)
    have eq : high a r (cut a c P (j-r))=1 := by
      refine popSingle jr jh keep ?_
      intro t w e u
      have := (hitHigh g.toRange (by omega) (by omega) w e).mp u
      have : t≤j := Nat.le_of_not_gt fun k => last _ k e u.1
      omega
    have lo (z) (_ : 0≤z) (h' : z<r) :
        T a (cut a c P (j-r)) z ↔ T a P z := by
      rw [hitLow g.toRange (by omega) h']
      exact ⟨fun t=>t.1,fun t=>⟨t,by have := s.separate z h' t i k (by omega) p; omega⟩⟩
    have := show low a r (cut a c P (j-r))=low a r P from popEq lo
    exact ⟨_,by show j-r<a; omega,a2,mt (sameGuard g (.inl (by omega))).mp m,
      (lo b (by omega) bh).mpr y.2.1,keep,by omega,by omega⟩
  obtain ⟨x,h,p,w,hx⟩ := oneEach g s m y v f (by
    intro i b' z; exact Nat.le_antisymm (Nat.le_of_not_gt fun k => e ⟨i,k,b',z⟩) (y.le z))
    (by
      intro i h' b' z
      exact Nat.le_antisymm (Nat.le_of_not_gt fun k => last _ k b' z)
        (Nat.le_of_not_gt fun k => a1 ⟨i,h',k,z⟩))
  have := show low a r (cut a c P x)=low a r P from popEq (fun i _ k => hx i (by omega))
  have := show high a r (cut a c P x)=high a r P from popEq (fun i _ k => hx i k)
  exact ⟨_,h,p,w,(hx b (by omega)).mpr y.2.1,(hx j jh).mpr q,by omega,by omega⟩

end
end EvenH
