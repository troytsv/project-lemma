import EightQuietPairBase
namespace Interval.Eight.Regular
variable {a : Nat}

theorem pairing (_lo:31≤a) : Pairing a := pairAny

theorem quietReply {P:Board} {g j x:Nat}
    (mode:g=3 ∨ g=4) (l:14≤j) (u:j≤a-g)
    (row:∀ z,z<a → (P z ↔ z≠j)) (cap:∀ z,P z→z<a+j)
    (gone:¬P a) (near:brief a P) (ev:pop P a (a+j)%2=0)
    (guard:j=a-3 → P (a+2) → P (2*a-4) → P (a+1))
    (t:a≤x) (p:P x) :
    ∃ y,a≤y ∧ y<a+j ∧ y≠x ∧ P y ∧
      brief a (duo a 8 P x y) ∧ pop (duo a 8 P x y) a (a+j)%2=0 ∧
      (j=a-3 → duo a 8 P x y (a+2) → duo a 8 P x y (2*a-4) → duo a 8 P x y (a+1)) := by
  obtain ⟨y,v,b⟩:=pairAny ⟨⟨mode,l,u,row⟩,cap,gone,near,ev,guard⟩ t p
  refine ⟨y,?_,cap _ v.1,fun e=>v.2 (.inl e.symm),v.1,b.near,b.even,b.guard⟩
  apply Nat.le_of_not_gt;intro h
  have e:=b.row _ h
  exact (e.mpr ((row _ h).mp v.1)).2 (.inl rfl)
#print axioms pairing
#print axioms quietReply
end Interval.Eight.Regular
