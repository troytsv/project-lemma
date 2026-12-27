import ArchGateGame
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem atFour (s : Size a c k n) (h : Room a c b P) (u : 4*a+k<b) :
    Frame a c k n (cut a c P (4*a)) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  refine ⟨⟨⟨h.toReady.keep s (by omega),
    fun i l q=>⟨h.haveAt _ l (by omega),by unfold D;omega⟩⟩,
    .inl ⟨rfl,rfl⟩,?_,?_⟩,.inl ⟨rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩,?_⟩
  · intro i l d;unfold cut D;rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega
  · intro i l d;unfold cut D;rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega
  intro i l d;unfold cut D;rw [and_iff_right (h.haveAt _ (by omega) (by omega))];omega

theorem same (s : Size a c k n) :
    key a k (cut a c P (4*a)) ↔ key a k P := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  have p (i) (l : lo a k≤i) (t : i≤hi a) : cut a c P (4*a) i ↔ P i :=
    and_iff_left (by unfold lo at l;unfold hi at t;unfold D;omega)
  have q (i) (l : lo a k≤i) (t : i≤hi a) : cut a c P (4*a) (i+a) ↔ P (i+a) :=
    and_iff_left (by unfold lo at l;unfold hi at t;unfold D;omega)
  have e:v a k (cut a c P (4*a))=v a k P:=popEq (fun _ l d=>p _ l (by omega))
  have d:w a k (cut a c P (4*a))=w a k P:=by
    apply popEq;intro y l r
    have u:=q (y-a) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at u;exact u
  have f(i) : First a k (cut a c P (4*a)) i ↔ First a k P i := by
    constructor
    · intro h;have :=h.high
      exact ⟨h.low,h.high,h.on.1,fun j l r t=>h.left _ l r ((q j l (by omega)).mpr t)⟩
    intro h;have :=h.high
    exact ⟨h.low,h.high,(q i h.low (by omega)).mpr h.on,fun j l r t=>h.left _ l r t.1⟩
  have t:lo a k≤hi a:=by unfold lo hi;omega
  simp only [key,q _ t (Nat.le_refl _),p _ t (Nat.le_refl _),e,d,f]

theorem through (s : Size a c k n) (o : n%2=1) (u : 2*n≤k+1) (h : Room a c b P)
    (t : 4*a+k<b) (r : x≤4*a+k) : goodAt a c off P x ↔ x=4*a ∧ key a k P := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  by_cases z:x=4*a
  · subst x;rw [goodAt,and_iff_right (h.haveAt _ (by omega) (by omega)),
      frameLaw s o u (atFour s h t),same s,and_iff_right rfl]
  have v(i:Nat):=Relay.lower s o h (x:=i) (by omega)
  exact iff_of_false (Quay.shield s o u (CapeRead.finalN s o h (by omega))
    (foundation s o) (acceptsAll s o) (support s o) h t v
    (CapeRead.diagonal s o h (by omega) (by omega) (by omega)) r z) (fun t=>z t.1)
#print axioms through
end Gate
end
end Current.Wide.Arch

