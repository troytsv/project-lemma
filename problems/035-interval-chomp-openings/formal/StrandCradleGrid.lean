import StrandCradleMasks
namespace Interval.Strand
noncomputable section
open Reply
variable {a c x y e : Nat} {P : Board}
set_option maxHeartbeats 1800000

def wire (a c e : Nat) (P : Board) :=
   (P (a+c-2) ∧ e=c) ∨ (¬P (a+c-2) ∧ e=c-2)

theorem Cradle.channels (s : Size a c) (g : Cradle a c P) (w : wire a c e P)
    (d : ∀ z, midRing a c z ∧ a+c≤z ∨ capRing a c z → Gone a c x y z) (z : Nat) :
    duo a c P x y z ↔ (baseRing a c z ∨ (a+c-2≤z ∧ z<a+e)) ∧ ¬Gone a c x y z := by
  have := s.line;have :=s.bound
  have m:=g.layers s
  rw [duo_eq]
  constructor
  · rintro ⟨q,n⟩
    refine ⟨?_,n⟩
    rcases g.zone _ q with r|r|r
    · exact .inl r
    · have t : z<a+c := Nat.lt_of_not_ge (fun v => n (d z (.inl ⟨r,v⟩)))
      right;unfold midRing at r
      have v : P (a+c-2) := by
        rcases show z=a+c-2 ∨ z=a+c-1 by omega with rfl|rfl
        · exact q
        exact m.mpr q
      rcases w with ⟨_,w⟩|⟨h,_⟩
      · omega
      exact (h v).elim
    exact (n (d z (.inr r))).elim
  rintro ⟨q,n⟩
  refine ⟨?_,n⟩
  rcases q with r|r
  · exact g.stock _ r
  rcases w with ⟨p,w⟩|⟨_,w⟩
  · rcases show z=a+c-2 ∨ z=a+c-1 by omega with rfl|rfl
    · exact p
    exact m.mp p
  omega

theorem Cradle.before (s : Size a c) (g : Cradle a c P) (b : P (a+c-2)) :
    Loss a c (mark a) (duo a c P (c-1) a) := by
  have :=s.line;have :=s.bound;have :=s.even
  refine (Left.border s).sealWith s
    ((Reply.action s).done (u:=1103) check16 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask16_1103 s,g.channels s (e:=c) (.inl ⟨b,rfl⟩) (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold Left.loose baseRing Gone D;omega
  intro z;rw [mask16_1103 s];unfold Left.pins;omega

def posts (a z : Nat) := z≤3 ∨ (a-1≤z ∧ z≤a+3)
def slots (a c e z : Nat) := (4≤z ∧ z<c) ∨ (a+4≤z ∧ z<a+e)
def rails (a c e z : Nat) := band 4 c z ∨ band (a+4) (a+e) z

theorem gridFrame (s : Size a c) (k : e=c ∨ e=c-2) :
    Frame a c (posts a) (slots a c e) (rails a c e) := by
  obtain ⟨_,_,_⟩ := s
  constructor
  · intro x q;unfold anchor at q;unfold posts;omega
  · intro x q;unfold slots at q;unfold posts;omega
  · intro x q
    rcases q with q|q <;> obtain ⟨t,h,z⟩ := closeBand q (by omega) <;>
      exact ⟨t,by unfold rails;grind,z⟩
  · intro t d;unfold rails band at d;unfold slots;omega
  · intro x q t h;unfold rails band at h;unfold posts at q;unfold D;omega
  · intro x q t h;unfold rails band at h;unfold posts at q;unfold D;omega
  intro z h t d;unfold rails band at h d;unfold D;omega

theorem Cradle.grid (s : Size a c) (g : Cradle a c P) :
    Loss a c (mark a) (duo a c P c (a+2)) := by
  have :=s.line;have :=s.bound;have :=s.even
  obtain ⟨e,w⟩ : ∃ e, wire a c e P := by
    by_cases b : P (a+c-2)
    · exact ⟨c,.inl ⟨b,rfl⟩⟩
    exact ⟨c-2,.inr ⟨b,rfl⟩⟩
  have k : e=c ∨ e=c-2 := w.imp And.right And.right
  refine (gridFrame s k).sealWith s
    ((Reply.action s).done (u:=24607) check16 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask16_24607 s,g.channels s w (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold slots baseRing Gone D;omega
  intro z;rw [mask16_24607 s];unfold posts;omega

theorem Cradle.outside (s : Size a c) (g : Cradle a c P)
    (k : x=c ∨ (x=c-1 ∧ ¬P (a+c-2))) :
    Loss a c (mark a) (duo a c P x (a-1)) := by
  have :=s.line;have :=s.bound;have :=s.even
  obtain ⟨e,w⟩ : ∃ e, wire a c e P := by
    by_cases b : P (a+c-2)
    · exact ⟨c,.inl ⟨b,rfl⟩⟩
    exact ⟨c-2,.inr ⟨b,rfl⟩⟩
  have v : e=c ∨ e=c-2 := w.imp And.right And.right
  have h : e≤x := by rcases k with k|⟨k,d⟩ <;> rcases w with ⟨u,t⟩|⟨u,t⟩ <;> first | omega | exact (d u).elim
  have eq (z : Nat) : duo a c P x (a-1) z ↔
      (z≤c ∧ z≠x) ∨ z=a ∨ (a+2≤z ∧ z<a+e) := by
    rw [g.channels s w (by intro t u;unfold midRing capRing at u;unfold Gone D;omega)]
    unfold baseRing Gone D;omega
  apply Bare.loss s
  refine ⟨fun z p => by rw [eq] at p;omega,by rw [eq];omega,by rw [eq];omega,
     by simp only [eq];omega,?_,?_⟩
  · have f : pop (duo a c P x (a-1)) 0 (c+1)+1=pop (fun _=>True) 0 (c+1) := by
      apply popDrop (x:=x) (by omega) (by omega) trivial
      intro z l r;rw [eq];simp;omega
    rw [popfull (P:=fun _=>True) (by intros;trivial)] at f;omega
  rw [Rim.popAdd _ (show a+1≤a+2 by omega) (by omega),
    pop0 (by intro z l r;rw [eq];omega),
    Rim.popAdd _ (show a+2≤a+e by omega) (by omega),
    popfull (l:=a+2) (by intro z l r;rw [eq];omega),
    pop0 (l:=a+e) (r:=a+c) (by intro z l r;rw [eq];omega)]
  omega
#print axioms Cradle.before
#print axioms Cradle.grid
#print axioms Cradle.outside
end
end Interval.Strand
