import CrestPassFifthFold
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


variable {B : Board}

theorem spareAt {l r : Nat} (b : Bands a B) (f : Pairs P B) (g : pop P l r%2=0)
    (s : 4*a+3≤l) (t : r≤5*a) (w : ∀ i, B i → i+1<l ∨ l≤i ∧ i+1<r ∨ r≤i)
    (p : P x) (u : l≤x) (v : x<r) (d : Free B x) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ y≠x ∧ Free B y := by
  induction n : pop P l r using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases g' : ∃ i, B i ∧ P i ∧ l≤i ∧ i+1<r
    · obtain ⟨i,e,p',lo,hi⟩:=g'
      have q:=(f _ e).mp p'
      have :=d _ e
      have h:=dropTwo (a:=a) (c:=0) (b:=r) p' q (by omega) lo (by omega)
        (by omega) hi (by omega) (by omega)
      obtain ⟨y,l,uy,py,k,g⟩:=ih (pop (duo a 0 P i (i+1)) l r) (by omega)
        (together b f e) (by omega) ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩ rfl
      exact ⟨y,l,uy,py.1.1,k,g⟩
    obtain ⟨y,l',u',q,m⟩:=popOther u v p g
    refine ⟨y,l',u',q,m,fun i e=>?_⟩
    have :=w i e
    exact ⟨fun z=>g' ⟨_,e,z ▸ q,by omega,by omega⟩,
      fun z=>g' ⟨_,e,(f _ e).mpr (z ▸ q),by omega,by omega⟩⟩

def XEven (a m : Nat) (P : Board) := pop P (4*a+3) (4*a+m+1)%2=0

theorem Zig.play (s : Size a c k m) (h : Desk a c 0 P) (g : Zig a k m b P)
    (t : XEven a m P) (p : P x) (u : 4*a+3≤x) :
    ∃ y, 4*a+3≤y ∧ P y ∧ x≠y ∧ Zig a k m b (duo a c P x y) ∧ XEven a m (duo a c P x y) := by
  have :=s.offset;have :=s.sum;have :=s.big;have :=s.wide;have :=g.hi;have :=h.stop _ p
  have bands:=g.bands s
  let B:=grid a k m b P
  have cross (i) (q : B i) : i+1<4*a+m+1 ∨ 4*a+m+1≤i := by
    rcases q with ⟨t,_,_,_,_,_⟩|⟨t,_,_,_,_⟩|⟨t,_,_,_,_⟩ <;> omega
  unfold XEven at *
  suffices ∃ y, 4*a+3≤y ∧ P y ∧ x≠y ∧ Pairs (duo a c P x y) B ∧ (x<4*a+m+1 ↔ y<4*a+m+1) by
    obtain ⟨y,l,q,d,r,k⟩:=this
    have :=h.stop _ q
    refine ⟨_,l,q,d,g.rest (fun _ v=>v.1.1) r,?_⟩
    by_cases e : x<4*a+m+1
    · have :=dropTwo (a:=a) (c:=c) (b:=4*a+m+1) p q d u e l (k.mp e) (by omega) (by omega)
      omega
    rw [popEq (Q:=P) (by intro i l r;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact t
  by_cases d : ∃ i, B i ∧ (x=i ∨ x=i+1)
  · obtain ⟨i,r,j⟩:=d
    have :=cross _ r;have :=bands.range _ r
    rcases j with rfl | rfl
    · exact ⟨_,by omega,(g.pairs _ r).mp p,by omega,together bands g.pairs r,by omega⟩
    refine ⟨i,by omega,(g.pairs _ r).mpr p,by omega,?_,by omega⟩
    rw [swapped]; exact together bands g.pairs r
  have m' : Free B x:=fun i t=>⟨fun w=>d ⟨_,t,.inl w⟩,fun w=>d ⟨_,t,.inr w⟩⟩
  obtain ⟨y,l,q,v,r,f⟩ : ∃ y, 4*a+3≤y ∧ P y ∧ y≠x ∧ Free B y ∧ (x<4*a+m+1 ↔ y<4*a+m+1) := by
    by_cases o : x<4*a+m+1
    · obtain ⟨y,l,r,q,d,f⟩:=spareAt bands g.pairs t (by omega) (by omega)
        (by intro i j;have :=cross _ j;have :=bands.range i j;omega) p u o m'
      exact ⟨_,l,q,d,f,by omega⟩
    have ev:=h.even
    rw [Rim.popAdd _ (j:=4*a+m+1) (by omega) (by omega)] at ev
    obtain ⟨y,l,r,q,d,f⟩:=spareAt (l:=4*a+m+1) (r:=5*a) bands g.pairs (by omega) (by omega)
      (by omega) (by intro i j;have :=cross _ j;have :=bands.range i j;omega)
      p (by omega) (h.stop _ p) m'
    exact ⟨_,by omega,q,d,f,by omega⟩
  refine ⟨_,l,q,v.symm,?_,f⟩
  intro j z
  have :=bands.range _ z;have :=m' _ z;have :=r _ z
  rw [duo_eq,duo_eq];apply and_congr (g.pairs _ z);unfold Gone D;omega

#print axioms Zig.play

end
end Screen.DuoPass.FifthHigh
