import CrestPassMidBank
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh
variable (s : Bounds a c k m) (h : Bank a c k m P)
include s h

theorem Bank.before (x:Nat) (l:x<4*a) (d:ForkLaw a c k m) : ¬goodAt a c off P x:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  by_cases b:x=4*a-1
  · subst x;exact h.last s
  by_cases g:4*a-m≤x
  · exact h.high s g (by omega) (.inl h.active)
  by_cases pt:P (5*a+1)
  · exact Skin.small s ⟨h.toLand,h.head,h.miss,pt⟩ d x (by omega)
  by_cases b:x≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤x)
  by_cases t:m<i
  · exact (CoastPass.center s.toSize s.e h.f (by omega) (j:=i) (by omega) (by omega)).reject
  by_cases e:left a i P%2=0
  · exact (h.early s (by omega) (by omega) e).reject
  have v:2≤i:=by
    by_cases d:i=1
    · subst i;unfold left at e;rw [pop0 (by intros;omega)] at e;omega
    omega
  apply (h.right s v (by omega) _).reject
  unfold tail
  rw [grow _ (by omega),bit0 (show ¬P (5*a) from fun p=>pt (h.sync.mp p)),Nat.add_zero]
  exact (h.sep _ (by omega) (by omega)).resolve_left e

theorem Bank.inside (l:4*a+3≤x) (u:x≤4*a+k+2) (p:P x) : Answer a c P x (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  apply h.root s l (by omega) p (fun z q _=>h.cap z q)
  right
  rw [popEq (Q:=P) (by intro z l u;apply and_iff_left;unfold D;omega),
    Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
    grow _ (by omega),bit0 h.skip,pop0 (by intros;omega),Nat.zero_add]
  exact h.parity

theorem Bank.shed (p:P x) (q:P y) (ne:x≠y)
    (l:4*a+k+3<x) (u:x≤5*a+1) (g:4*a+k+3<y) (v:y≤5*a+1)
    (sync : duo a c P x y (5*a) ↔ duo a c P x y (5*a+1))
    (same : ∀ i, 1≤i → i≤m → Fork.tail a k i P%2=0 → (x<4*a+k+i+1 ↔ y<4*a+k+i+1)) :
    Bank a c k m (duo a c P x y):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P x y
  have eq(z)(l:z≤4*a+k+3) : R z ↔ P z:=by
    unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>(eq _ (by omega)).mpr (h.f.haveAt _ l u)⟩
  have keep (i) (l:1≤i) (u:i≤m) (e:Fork.tail a k i P%2=0):Fork.tail a k i R%2=0:=by
    unfold Fork.tail at *
    by_cases b:x<5*a
    · have t:=same m (by omega) (by omega) (by rw [pop0 (by intros;omega)])
      exact Fork.keepRight p q ne b (by omega) (by omega) (by omega) (same _ l u e) e
    have t:=same m (by omega) (by omega) (by rw [pop0 (by intros;omega)])
    rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact e
  have pre(i)(u:i≤m):Fork.xs a i R=Fork.xs a i P:=popEq (by intro z l u;exact eq _ (by omega))
  have total:pop R (4*a+1) (5*a)%2=0:=by
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
      popEq (Q:=P) (by intro z l u;exact eq _ (by omega))]
    have g:=keep 3 (by omega) (by omega) h.parity
    have v:=h.sum
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega)] at v
    have q:=h.parity;unfold Fork.tail at g q;omega
  refine ⟨⟨⟨f,fun z p l=>h.top _ p.1.1 l⟩,(eq _ (by omega)).mpr h.head,
    (fun p=>h.miss p.1.1),(eq _ (by omega)).mpr h.third,total,?_⟩,fun _ p=>h.cap _ p.1.1,sync,
    (eq _ (by omega)).mpr h.active,(eq _ (by omega)).mpr h.mid,(eq _ (by omega)).mpr h.second,
    (fun p=>h.skip p.1.1),keep _ (by omega) (by omega) h.parity,?_⟩
  · rw [show duo a c P x y=R from rfl,pre _ (by omega)];exact h.pre
  intro i l u
  rw [show duo a c P x y=R from rfl,pre _ u]
  exact (h.sep _ l u).imp id (keep _ l u)

#print axioms Bank.before
#print axioms Bank.shed

end
end Screen.DuoPass.Middle
