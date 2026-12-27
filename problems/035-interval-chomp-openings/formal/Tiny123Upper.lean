import Tiny123Flat
namespace Interval.Tiny
noncomputable section
variable {a b x y u v r m : Nat} {P Q : Board}
set_option maxHeartbeats 1200000

theorem upper (s : Size a r) (g : ∀ z,z<a → (P z ↔ z<r))
    (b : ∀ z,a≤z → P z → a<z ∧ z<2*a)
    (e : pop P a (2*a)%2=0) : Calm a P := by
  have :=s.low;have :=s.row
  induction eq : pop P a (2*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    apply defend (fun _=>⟨0,by omega,(g _ (by omega)).mpr (by omega)⟩)
    intro x p
    by_cases l : x<a
    · have u:=(g x l).mp p
      by_cases x₁ : x≤1
      · apply drop s g u (by omega : 3<r) (by omega)
        intro y q d
        have :=b y d q
        unfold Gone D;omega
      apply drop s g u (by omega : 1<r) (by omega)
      intro y q d
      have :=b y d q
      unfold Gone D;omega
    have o:=b x (by omega) p
    obtain ⟨y,j,k,q,d⟩:=popOther (by omega) o.2 p e
    have z:=removeTwo p q d (by omega) o.2 j k (by omega : 2*a≤a+a)
    refine ⟨y,⟨q,by unfold D;omega⟩,ih _ (by omega : pop (duo a 3 P x y) a (2*a)<m)
      ?_ (fun _ l v=>b _ l v.1.1) (by omega) rfl⟩
    intro z h
    unfold duo cut D;rw [g z h]
    omega

theorem removeOne (g : ∀ t,a+1≤t → t<2*a → (P t ↔ t≠x))
    (q : ¬P a) (l : a+1≤x) (u : x<2*a) :
    pop P a (2*a) + 2 = a := by
  have h :=popDrop l u (P:=fun _=>True) (Q:=P) trivial
    (by intro t v w;rw [g t v w,true_and])
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at h
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),pop0 (r:=a+1) (by
    intro t v w;rw [show t=a by omega];exact q)]
  omega

theorem removeSeveral (g : ∀ t,a+1≤t → t<2*a → (P t ↔ t≠a+1 ∧ t≠2*a-2 ∧ t≠x))
    (q : ¬P a) (l : a+2≤x) (u : x<2*a) (e : x≠2*a-2) (h : 10≤a) :
    pop P a (2*a) + 4 = a := by
  have t:=removeOne (a:=a) (x:=x) (P:=fun t=>a<t ∧ t≠x)
    (by intro t d f;omega) (by omega) (by omega) u
  have v:=popDrop (l:=a) (r:=2*a) (x:=a+1) (by omega) (by omega)
    (P:=fun t=>a<t ∧ t≠x) (Q:=fun t=>a<t ∧ t≠x ∧ t≠a+1)
    (by omega) (by intro i j k;omega)
  have w:=popDrop (l:=a) (r:=2*a) (x:=2*a-2) (by omega) (by omega)
    (P:=fun t=>a<t ∧ t≠x ∧ t≠a+1) (Q:=P)
    (by omega) (by
      intro i j k
      by_cases s : i=a
      · subst i; exact iff_of_false q (by omega)
      rw [g i (by omega) k];omega)
  omega

#print axioms upper
end
end Interval.Tiny

