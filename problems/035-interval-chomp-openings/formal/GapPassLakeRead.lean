import GapPassLakeFlip
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 150000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


structure Bridge (f g : Nat→Joint) : Prop where
  tailEq: ∀ j,5≤j → g j=f j
  terminal: ∀ {w:Tag} {c:Context}, c∈allowed w → (g 4,g 3,g 2,g 1)∈final w →
    doneAt (f 3) (f 2) (f 1) Profile.right (takeOne (f 4) c)=1

theorem normal (h:(f 2).q=true ∨ (f 1).h=true) : Bridge f (alt f) := by
  refine ⟨fun j l=>by simp only [alt,tw,ite_eq_right (show j≠3 by omega),ite_eq_right (show j≠4 by omega)],?_⟩
  intro w c d e
  have b:w=.dp → (alt f 2).q=true:=by
    intro t
    rcases h with h|h
    · exact h
    subst w
    have q : (alt f 1).h=false:=by
      simp only [Lake.final,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with e|e <;> rw [show alt f 1=Profile.pair by exact (congrArg (fun a=>a.2.2.2) e)] <;> rfl
    change (f 1).h=false at q;rw [h] at q;contradiction
  have p:=stop d e b
  simp only [alt,tw,show ¬ (4:Nat)=3 by decide,show ¬ (2:Nat)=3 by decide,show ¬ (1:Nat)=3 by decide,
    show ¬ (2:Nat)=4 by decide,show ¬ (1:Nat)=4 by decide,ite_true,ite_false] at p
  exact p

def special (f:Nat→Joint) (j:Nat):Joint:=if j=1 then Profile.pair else if j=2 then solid else alt f j
theorem second (h₁:f 1=behindH) (h₂:f 2=behindH) (h₃:f 3=solid) (h₄:f 4=behindH):
    Bridge f (special f):=by
  refine ⟨fun j l=>by simp only [special,alt,tw,ite_eq_right (show j≠1 by omega),
    ite_eq_right (show j≠2 by omega),ite_eq_right (show j≠3 by omega),ite_eq_right (show j≠4 by omega)],?_⟩
  intro w c d e
  have p:(solid,behindH,solid,Profile.pair)∈final w:=by
    have q:special f 4=solid:=by simp [special,alt,tw,h₄,h₃];rfl
    have b:special f 3=behindH:=by simp [special,alt,tw,h₄,h₃];rfl
    rw [q,b] at e;exact e
  have t:w=.hgap:=by
    revert p;cases w <;> decide +kernel
  rw [h₁,h₂,h₃,h₄]
  subst w;exact stopTwo d

variable {g : Nat → Joint}

theorem drive (a:Bridge f g) {c : Context} (n : Nat)
    (h : Good g w (3+2*n+1)) (d : c ∈ allowed w) (b : ∀ t, c≠.start t) :
    CrestRead.inside f Profile.right n (takeOne (f (3+2*n+1)) c)=1 := by
  induction n generalizing c w with
  | zero =>
    change Good g w 4 at h
    cases h with
    | tail e => exact a.terminal d e
    | grow l _ _ => omega
  | succ n ih =>
    have e : 3+2*(n+1)+1=3+2*n+1+2 := by omega
    rw [e] at h ⊢
    obtain ⟨_,u,z⟩:=h.advance (by omega)
    have t:=prog d u
    rw [Lake.next b,a.tailEq _ (by omega),a.tailEq _ (by omega)] at t
    rw [CrestRead.inside]
    exact ih z t (by intro _ h;cases h)

theorem boot (a:Bridge f g) (n s : Nat) (h : Good g w (3+2*n+3)) (d : Context.start s ∈ allowed w) :
    CrestRead.inside f Profile.right n (header n f s)=1 := by
  rw [show 3+2*n+3=3+2*n+1+2 by omega] at h
  obtain ⟨_,u,z⟩:=h.advance (by omega)
  rw [a.tailEq _ (by omega),a.tailEq _ (by omega)] at u
  exact drive a n z (prog d u) (by intro _ h;cases h)

theorem read {p:Joint} (s : Bounds a c k m) {z : Nat} (f : Ready a c P)
    (cap : ∀ x, P x → x<4*a) (d0 : P (2*a)) (q0 : P (3*a)) (l : 6≤r)
    (u : r≤m) (e : r%2=0) (v : Line a k m z P)
    (bg: Bridge (joint a k P) g) (start : Context.start z ∈ allowed w) (pad : (w,p,p) ∈ arrows w)
    (padTop : ∀ j, r<j → j≤m → joint a k P j=p) (b : Good g w r) :
    Loss a c off P := by
  have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  obtain ⟨i,ik⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,bn⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine (lowerBoard s.toSize (CrestWord.certify ik bn) f (fun x p=>Nat.le_of_lt (cap x p))).mp (calculate.mpr ?_)
  have t : Profile.tip a P=Profile.right := by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨d0,q0,fun p=>Nat.lt_irrefl _ (cap _ p)⟩
  rw [t,v i ik]
  refine boot bg n z ?_ start
  rw [bn]
  exact Good.pad pad (by omega) u (by omega) (fun j l u=>(bg.tailEq _ (by omega)).trans (padTop _ l u)) b

#print axioms read
end Bay
end
end Screen.DuoPass.FifthHigh
