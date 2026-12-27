import DuoPassWBase
import ZeroPassHBase
import ZeroPassClose2
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
open Dawn
namespace Wing



open ZeroRead.Spur
variable {t L : Nat}

def Low (a k m j : Nat) (P : Board) := P (3*a+(k+m)) ∧
  ∀ z, 1≤z → z≤m-2 → (P (3*a+z) ↔ z≠3 ∧ z≠j)

theorem three (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=1)
    (mid : Mid a k m P) (e : ys a k P%2=0) (l : 4≤j) (u : j≤m-2)
    (r : Low a k m j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine rise3 (I:=Low a k m j) s (evenTop s) (closeBoth s).1 (closeBoth s).2 h d mid
    (fun p=>((r.2 _ (by omega) (by omega)).mp p).1 rfl) e r ?_ ?_
    (fun _ h=>(h.2 _ (by omega) (by omega)).mpr (by omega))
  · intro P Q t sub ke
    refine ⟨ke _ (by omega) t.1,?_⟩
    intro y l u;rw [←t.2 _ l u];exact ⟨sub _,ke _ (by omega)⟩
  rintro Q v z _ ⟨_,w⟩
  have f : Room a c (3*a) (cut a c Q (3*a+1)):=⟨v.f.toReady.keep s.toSize (by omega),
    fun x l u=>⟨v.f.haveAt _ l u,by unfold D;omega⟩⟩
  refine (Interval.recursion.mp w).2 ⟨_,downNext s f ⟨v.q0,by unfold D;omega⟩
    (fun q=>q.2 (.inl rfl)) ⟨(z.2 _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩
    (fun p=>((z.2 _ (by omega) (by omega)).mp p.1).1 rfl) l u ?_ ⟨z.1,by unfold D;omega⟩ ?_⟩
  · intro t l u;rw [cut,z.2 _ (by omega) u];unfold D;omega
  intro y q b;have :=v.top _ q.1 b;have :=q.2;unfold D at this;omega

theorem Block.lower (s : Bounds a c k m) (p : Block a c k m L P)
    (l : 4≤j) (u : j≤m-2) : ¬goodAt a c off P (3*a+j) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  rintro ⟨b,d⟩
  generalize w : (if ys a k (cut a c P (3*a+j))%2=0 then 3 else 2)=t
  have y : (t=3 ∧ ys a k (cut a c P (3*a+j))%2=0) ∨
      (t=2 ∧ ys a k (cut a c P (3*a+j))%2=1) := by split at w <;> omega
  let R:=duo a c P (3*a+j) (3*a+t)
  have q (z) (u : z≤k+3) : R (3*a+z) ↔ z≠j ∧ z≠t := by
    unfold R;rw [duo_eq,and_iff_right (p.q _ u)];unfold Gone D;omega
  have hi : R (3*a+(k+m)) := ⟨⟨p.run _ p.hi (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have cap (x) (r : R x) (l : 4*a≤x) :
      x=4*a+1 ∨ 4*a+k+3<x ∧ x<4*a+k+m := by
    have :=p.top _ r.1.1 l;have d:=r.2;have :=r.1.2;unfold D at this d;omega
  have h : Rail a c k R := by
    refine ⟨kept s.toSize p.f (by omega) (by omega), (q 0 (by omega)).mpr (by omega),
      (q 1 (by omega)).mpr (by omega),⟨⟨p.one,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro x t l;have :=cap x t l;omega
  have mid : Mid a k m R := fun t b g=>(q _ (by omega)).mpr (by omega)
  have r : cut a c P (3*a+j) (3*a+t):=⟨p.q _ (by omega),by unfold D;omega⟩
  have v : hs a R%2=1 := by
    unfold R duo;rw [dual s r (by omega) (by omega),dual s b (by omega) (by omega)]
    have :=p.debt;omega
  have z : ys a k R=ys a k (cut a c P (3*a+j)) := by
    apply popEq;intro x l u;apply and_iff_left_of_imp;intro g
    have :=g.2;unfold D at this ⊢;omega
  refine (Interval.recursion.mp d).2 ⟨_,r,?_⟩
  rcases y with ⟨t',e⟩|⟨t',e⟩
  · refine three (P:=R) s h v mid (by rw [z,e]) l u ⟨hi,?_⟩
    intro i a b;rw [q _ (by omega)];omega
  refine oddReach (P:=R) s (evenTop s)
    ⟨h,by rw [q _ (by omega)];omega,v,by rw [z,e]⟩ ⟨(q _ (by omega)).mpr (by omega),hi,?_⟩
  intro x r l;have :=cap x r (by omega);omega

#print axioms Block.lower
end Wing
end
end Screen.DuoPass.FifthHigh
