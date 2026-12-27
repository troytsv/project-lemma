import CrestPassFifthGoal
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


theorem dropTwo {l b : Nat} (p : P x) (q : P y) (d : x≠y) (u : l≤x) (v : x<b)
    (s : l≤y) (t : y<b) (w : b≤x+a) (e : b≤y+a) :
    pop (duo a c P x y) l b + 2 = pop P l b := by
  have m := popDrop (Q:=cut a c P x) u v p (by
    intro z r f;unfold cut D;exact and_congr_right (fun _ => by omega))
  have n := popDrop (Q:=duo a c P x y) s t (show cut a c P x y from ⟨q,by unfold D;omega⟩)
    (by intro z r f;unfold duo cut D;exact and_congr_right (fun _ => by omega))
  omega

theorem Desk.pair {z} (s : Size a c k m) (h : Desk a c z P)
    (p : P x) (q : P y) (u : 4*a+3≤x) (v : 4*a+3≤y) (d : x≠y) :
    Desk a c z (duo a c P x y) := by
  have :=h.stop _ p;have :=h.stop _ q
  refine ⟨⟨(h.f.toReady.keep s (show 2*a≤x by omega)).keep s (by omega),?_⟩,
    fun t r=>h.stop t r.1.1,?_,?_⟩
  · exact fun t l g=>⟨⟨h.f.haveAt t l g,by unfold D;omega⟩,by unfold D;omega⟩
  · intro i g;rw [duo_eq,h.small i g];unfold Gone D;omega
  have := h.even
  have := dropTwo (a:=a) (c:=c) (b:=5*a) p q d u (by omega) v (by omega) (by omega) (by omega)
  omega

def Pairs (P B : Board) : Prop := ∀ i, B i → (P i ↔ P (i+1))

structure Bands (a : Nat) (B : Board) : Prop where
  range : ∀ i, B i → 4*a+3≤i ∧ i+1<5*a
  sep : ∀ i j, B i → B j → i=j ∨ i+1<j ∨ j+1<i

variable {B : Board}
def Free (B : Board) (x : Nat) := ∀ i, B i → x≠i ∧ x≠i+1

theorem together (b : Bands a B) (f : Pairs P B) (e : B i) :
    Pairs (duo a c P i (i+1)) B := by
  intro j t
  have :=b.range i e;have :=b.range j t;have :=b.sep i j e t
  rw [duo_eq,duo_eq]; apply and_congr (f _ t); unfold Gone D;omega

theorem spare {z} (s : Size a c k m) (h : Desk a c z P)
    (b : Bands a B) (f : Pairs P B) (p : P x) (u : 4*a+3≤x) (d : Free B x) :
    ∃ y, 4*a+3≤y ∧ P y ∧ y≠x ∧ Free B y := by
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    by_cases g : ∃ i, B i ∧ P i
    · obtain ⟨i,e,r⟩:=g
      have q:=(f _ e).mp r
      have :=b.range _ e
      have :=d _ e
      have :=h.stop _ p
      have w := h.pair s r q (by omega) (by omega) (by omega)
      have dec := size_down (Q:=duo a c P i (i+1)) (fun _ r=>r.1.1) r
        (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      obtain ⟨y,l,py,k,g⟩:=ih _ (t ▸ dec) w (together b f e)
        ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩ rfl
      exact ⟨y,l,py.1.1,k,g⟩
    obtain ⟨y,l,_,q,m⟩:=popOther u (h.stop _ p) p h.even
    refine ⟨y,l,q,m,fun i t=>⟨?_,?_⟩⟩
    · exact fun w=>g ⟨_,t,w ▸ q⟩
    exact fun w=>g ⟨_,t,(f _ t).mpr (w ▸ q)⟩

theorem mate {z} (s : Size a c k m) (h : Desk a c z P)
    (b : Bands a B) (f : Pairs P B) (p : P x) (u : 4*a+3≤x) :
    ∃ y, 4*a+3≤y ∧ P y ∧ x≠y ∧ Pairs (duo a c P x y) B := by
  by_cases e : ∃ i, B i ∧ (x=i ∨ x=i+1)
  · obtain ⟨i,t,l⟩:=e
    have :=b.range i t
    rcases l with rfl | rfl
    · exact ⟨_,by omega,(f _ t).mp p,by omega,together b f t⟩
    refine ⟨i,by omega,(f _ t).mpr p,by omega,?_⟩
    rw [swapped]; exact together b f t
  have m : Free B x := fun i t=>⟨fun w=>e ⟨_,t,.inl w⟩,fun w=>e ⟨_,t,.inr w⟩⟩
  obtain ⟨y,l,q,d,r⟩:=spare s h b f p u m
  refine ⟨_,l,q,d.symm,?_⟩
  intro j t
  have :=b.range j t;have :=m _ t;have :=r _ t
  rw [duo_eq,duo_eq];apply and_congr (f _ t);unfold Gone D;omega

#print axioms mate

end
end Screen.DuoPass.FifthHigh
