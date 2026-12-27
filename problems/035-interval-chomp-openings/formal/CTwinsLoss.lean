import CTwins
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

variable {l r : Nat}
theorem Twins.lift (h : Twins a p l r P Q)
    (b : ∀ j, P j → j<n) (d : ∀ j, Q j → j<n)
    (loss : Loss a (p+4) (EvenCut.earlier a (p+4)) P) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) Q := by
  induction s : count P n + count Q n using Nat.strongRecOn generalizing P Q with
  | ind k ih =>
    rw [recursion] at loss ⊢
    refine ⟨fun v=>loss.1 (h.testEq.mpr v),?_⟩
    rintro ⟨x,t,g⟩
    have dec := dropSize a (p+4) t n (d _ t)
    suffices help : (∃ y, P y ∧ Twins a p l r (cut a (p+4) P y) (cut a (p+4) Q x)) ∨
        (∃ y, cut a (p+4) Q x y ∧ Twins a p l r P (duo a (p+4) Q x y)) by
      rcases help with ⟨y,m,u⟩|⟨y,m,u⟩
      · have j := dropSize a (p+4) m n (b _ m)
        exact loss.2 ⟨y,m,ih _ (show count (cut a (p+4) Q x) n+count (cut a (p+4) P y) n<k
          by omega) u.symm (fun z v=>d z v.1) (fun z v=>b z v.1) g rfl⟩
      have j := dropSize a (p+4) m n (d _ m.1)
      exact (recursion.mp g).2 ⟨y,m,ih _
        (show count P n+count (duo a (p+4) Q x y) n<k by unfold duo; omega)
        u b (fun z v=>d z v.1.1) (recursion.mpr loss) rfl⟩
    by_cases f : zone l r x
    · by_cases e : ∃ j, zone l r j ∧ P j
      · obtain ⟨y,w,u⟩ := e
        exact .inl ⟨y,u,h.inside w f u t⟩
      have eq := pop0 (P:=P) (r:=r) (l:=l) fun i b c z=>e ⟨i,⟨b,c⟩,z⟩
      obtain ⟨y,z,w,d,n⟩ := popOther f.1 f.2 t (by rw [←h.size,eq])
      have u := h.symm.pair (p:=p) f ⟨z,w⟩ t d n e
      exact .inr ⟨y,u.1,u.2.symm⟩
    exact .inl ⟨x,(h.same _ f).mpr t,h.outside f⟩

theorem Twins.eq (h : Twins a p l r P Q)
    (b : ∀ j, P j → j<n) (d : ∀ j, Q j → j<n) :
    Loss a (p+4) (EvenCut.earlier a (p+4)) P ↔
    Loss a (p+4) (EvenCut.earlier a (p+4)) Q :=
  ⟨h.lift b d,h.symm.lift d b⟩
#print axioms Twins.eq

end
end Current.Fan
