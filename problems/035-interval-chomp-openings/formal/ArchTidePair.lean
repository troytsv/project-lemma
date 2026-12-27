import ArchTideSide
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
theorem Shelf.thin (s : Size a c k n) (h : Shelf a c k n P)
    (p : P x) (l : 4*a+k≤x) :
    Shelf a c k n (cut a c P x) ∧
    pop (cut a c P x) (3*a) (4*a)=pop P (3*a) (4*a) ∧
    tips a k (cut a c P x)+1=tips a k P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big;have :=h.bound _ p
  refine ⟨⟨h.toReady.keep s (by omega),fun i t=>h.bound i t.1,
    fun i d g=>⟨h.row i d g,by unfold D;omega⟩,fun t=>h.hole t.1,
    fun i d g=>⟨h.start i d g,by unfold D;omega⟩⟩,
    popEq (Q:=P) (fun _ _ _=>and_iff_left (by unfold D;omega)),?_⟩
  exact popDrop l (by omega) p (by intro i d g;unfold cut;apply and_congr_right;intro;unfold D;omega)

theorem Deep.lower (s : Size a c k n) (o : n%2=1) (w : n+4≤k) (v : Portable a c k n)
    (h : Deep a c k n P) (p : P x) (e : x<4*a) : Play a c off true (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.big
  by_cases g:x≤2*a+k ∨ 3*a+(n-1)≤x ∧ x≤3*a+k
  · exact h.toShelf.under s v h.odd p g
  by_cases l:x<3*a
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a+k≤x)
    have z:2*a+k+j≠3*a-1:=fun t=>h.hole (t ▸ p)
    have u:=h.rightStep s o w v (j:=j) (by omega) (by omega) rfl
    exact .pick u.2.1 u.2.2
  by_cases x₀:x=3*a
  · subst x;have u:=h.zero s o; exact .pick u.2.1 u.2.2
  by_cases x₁:x=3*a+1
  · subst x
    by_cases b:P (4*a-2)
    · have u:=h.lastOn s v b;exact .pick u.2.1 u.2.2
    have u:=h.lastOff s (by omega) v b;exact .pick u.2.1 u.2.2
  have :=h.bound _ p
  have u:=h.third s v p (by omega) (by omega) (by omega)
  exact .pick u.2.1 u.2.2

theorem Shelf.loss (s : Size a c k n) (o : n%2=1) (w : n+4≤k) (v : Portable a c k n)
    (h : Shelf a c k n P) (q : pop P (3*a) (4*a)%2=1) (t : tips a k P%2=0) :
    Loss a c off P := by
  induction z : tips a k P using Nat.strongRecOn generalizing P with
  | ind b ih =>
    by_cases e:tips a k P=0
    · apply Pier.loss s v (h.pier s ?_) q
      intro y p
      rcases h.bound y p with d|⟨l,r⟩
      · exact d
      exact False.elim (Rim.popVoid e l (by omega) p)
    have d:=h.deep s q t e
    refine .all id ?_
    intro x p
    by_cases l:x<4*a
    · exact d.lower s o w v p l
    have :=h.bound _ p
    obtain ⟨y,g,f,r,m⟩:=popOther (by omega : 4*a+k≤x) (by omega : x<5*a-1) p t
    have u:cut a c P x y:=⟨r,by unfold D;omega⟩
    obtain ⟨h₁,q₁,t₁⟩:=h.thin s p (by omega)
    obtain ⟨h₂,q₂,t₂⟩:=h₁.thin s u g
    exact .pick u (ih _ (by omega) h₂ (by rw [q₂,q₁,q]) (by omega) rfl)

theorem Shelf.exact (s : Size a c k n) (o : n%2=1) (w : n+4≤k) (v : Portable a c k n)
    (h : Shelf a c k n P) :
    Loss a c off P ↔ pop P (3*a) (4*a)%2=1 ∧ tips a k P%2=0 := by
  refine ⟨?_,fun u=>h.loss s o w v u.1 u.2⟩
  intro r
  have b:pop P (3*a) (4*a)%2=1:=by
    apply Classical.byContradiction;intro g
    exact (Interval.recursion.mp r).2 ⟨_,h.cross s v (by omega)⟩
  refine ⟨b,?_⟩
  apply Classical.byContradiction;intro t
  obtain ⟨x,l,u,p⟩:=popPoint (P:=P) (l:=4*a+k) (r:=5*a-1)
    (fun d=>t (by unfold tips;rw [d]))
  obtain ⟨h₁,q₁,t₁⟩:=h.thin s p l
  exact (Interval.recursion.mp r).2 ⟨x,p,h₁.loss s o w v (by rw [q₁,b]) (by omega)⟩
#print axioms Deep.lower
#print axioms Shelf.exact
end Tide
end
end Current.Wide.Arch

