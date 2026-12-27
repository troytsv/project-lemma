import EightJetEndStrip
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

variable {f:Bool}

theorem Strip.reply (b:Strip a j d P) (_p:P x) (l:a+5≤x)
    (k:pop (cut a 8 P x) (a-1) (a-1+j)%2=0)
    (z:below a j (cut a 8 P x) ∨
      (a+11≤x ∧ pop (cut a 8 P x) (2*a-1+(j-7)) (2*a-1+j)%2=0)) :
    Loss a 8 (trigger a) (cut a 8 P x) := by
  have lo:=b.lo;have o:=b.odd;have h:=b.h;have u:=b.l;have t:=b.lim
  let Q:=cut a 8 P x
  have r:∀z,z<a-1→(Q z ↔ initial a z ∧ z≠j-1):=by
    intro z m;rw [show Q z=(P z ∧ ¬D a 8 x z) from rfl,b.row _ m,and_iff_left (by unfold D;omega)]
  have old:∀z,a-1≤z→z<a+5→Q z:=fun z d e=>
    ⟨(b.low _ d (by omega)).mpr (by omega),by unfold D;omega⟩
  have cap:∀z,Q z→z<a-1+j ∨ 2*a-1+(j-7)≤z ∧ z<2*a-1+j:=
    fun z v=>b.cap _ v.1
  rcases z with bo|⟨a0,d0⟩
  · apply Position.loss lo (j:=j)
    have c:core a Q%2=1:=by
      have w:=popDrop (P:=fun _=>True) (Q:=Q) (x:=j-1) (by omega:11≤j-1)
        (by omega:j-1<a-12) trivial (by
          intro z d e;rw [r _ (by omega)];unfold initial hole;simp;omega)
      rw [popfull (fun _ _ _=>trivial)] at w;unfold core;omega
    refine ⟨u,h,?_,?_,cap,⟨255,by decide,?_⟩,?_,.inl bo⟩
    · exact fun _ t=>b.front.1 _ t.1
    · change ¬Q (j-1);rw [r _ (by omega)];simp
    · have a0:digits Q 0 11=2047:=by
        rw [digFull (by intro z t;rw [r _ (by omega)];unfold initial hole;omega)]
      have a1:digits Q (a-3) 8=255:=by
        rw [digFull (by
          intro z d
          by_cases l:a-3+z<a-1
          · rw [r _ l];unfold initial hole;omega
          exact old _ (by omega) (by omega))]
      change neat 255 a Q;rw [neat,read,a0,a1,c];rfl
    change pop Q (a-1) (a-1+j)%2=0 at k
    rw [evenPrefix (P:=Q) (y:=a+5) (by omega) (by omega) old] at k
    change pop Q (a+5) (a-1+j)%2=0;omega
  exact regular lo o (j:=j) ⟨b.front.cutAt (Nat.zero_le _),u,h,r,fun _ p t=>
    ⟨(b.low _ p (by omega)).mpr (by omega),by unfold D;omega⟩,cap,k,d0⟩

theorem Base.upper (b:Base a P f) (s:Start a j d f)
    (l:j-7≤i) (h:i<j-d) (k:(j-(if d=0 then 0 else 1))%2=0) (z:d%2=0) :
    together a P (j-1) (2*a-1+i) := by
  have q:=b.strip s
  have lo:=b.lo;have a1:=q.l;have a2:=q.h;have a3:=q.lim;have o:=b.odd
  have w:j≤a-13 ∨ 0<d:=by split at k <;> omega
  have y:cut a 8 P (j-1) (2*a-1+i):=
    (q.high _ (by omega) (by omega) (by omega)).mpr (by omega)
  apply punch (b.active (by omega) (by omega)) y.1 y.2 (by unfold D;omega)
  apply q.reply y (by omega)
  · have r:=q.countLow
    rw [popEq (Q:=cut a 8 P (j-1)) (by intro z l r;rw [cut];apply and_iff_left;unfold D;omega)]
    split at r <;>split at k <;>omega
  right;refine ⟨by omega,?_⟩
  have d0:=popDrop (Q:=duo a 8 P (j-1) (2*a-1+i))
    (by omega:2*a-1+(j-7)≤2*a-1+i) (by omega:2*a-1+i<2*a-1+j) y
    (by intro x l h;rw [duo,cut];apply and_congr_right;intro _;unfold D;omega)
  rw [q.countHigh w] at d0;unfold duo at d0;omega

theorem Base.lower (b:Base a P f) (s:Start a j d f)
    (l:6≤i) (h:i<j-d) (k:(j-(if d=0 then 0 else 1))%2=1)
    (z:i≤j-7 ∨ (12≤i ∧ (i-(j-7))%2=0)) :
    together a P (j-1) (a-1+i) := by
  have q:=b.strip s
  have lo:=b.lo;have a1:=q.l;have a2:=q.h;have a3:=q.lim;have o:=b.odd
  have y:cut a 8 P (j-1) (a-1+i):=(q.low _ (by omega) (by omega)).mpr (by omega)
  apply punch (b.active (by omega) (by omega)) y.1 y.2 (by unfold D;omega)
  apply q.reply y (by omega)
  · have r:=q.countLow
    have t:=popDrop (Q:=duo a 8 P (j-1) (a-1+i))
      (by omega:a-1≤a-1+i) (by omega:a-1+i<a-1+j) y
      (by intro x l h;rw [duo,cut];apply and_congr_right;intro _;unfold D;omega)
    unfold duo at t
    split at r <;>split at k <;>omega
  rcases z with j0|⟨j0,v⟩
  · left;intro x t
    rcases q.cap _ t.1 with w|w
    · exact w
    exact (t.2 (by unfold D;omega)).elim
  right;refine ⟨by omega,?_⟩
  by_cases w:i≤j-7
  · rw [pop0 (fun x l h t=>t.2 (by unfold D;omega))]
  rw [Rim.popAdd _ (by omega:2*a-1+(j-7)≤2*a-1+i) (by omega),
      pop0 (fun x (l:2*a-1+i≤x) h t=>t.2 (by unfold D;omega))]
  rw [popfull (fun x l h=>⟨(q.high x l (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩)]
  omega

end
end Interval.Eight.Jet.End
