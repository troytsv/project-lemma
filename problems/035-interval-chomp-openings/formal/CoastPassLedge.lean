import CoastPassLedgeQ
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand


theorem Frame.loss (s:Bounds a c k n) (h:Frame a c k n r i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction t:count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    have idx:=h.idx
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,b⟩
    have :=h.top x p
    by_cases lo:x≤3*a
    · exact localLow s h.f h.q0 h.q ⟨n+2,by omega,by omega,h.mid _ (by omega) (by omega)⟩
        (fun z q=>by have :=h.top z q;omega) h.d x lo ⟨p,b⟩
    by_cases mi:3*a+n<x ∧ x≤4*a
    · exact h.place s x (.inl mi.1) mi.2 p b
    by_cases pin:x=3*a+r
    · subst x
      by_cases v:P (4*a+r)
      · exact h.onPin s v b
      exact h.place s _ (.inr ⟨rfl,v⟩) (by omega) p b
    apply (recursion.mp b).2
    have go (y) (q:cut a c P x y) (v:Frame a c k n r i (duo a c P x y)) :
        ∃ y, cut a c P x y ∧ Loss a c off (cut a c (cut a c P x) y) := by
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
      exact ⟨y,q,ih _ (t ▸ dec) v rfl⟩
    by_cases top:4*a<x
    case neg =>
      obtain ⟨y,q,v|v⟩:=h.onQ s (by omega) (by omega) pin p
      · exact ⟨y,q,v⟩
      exact go y q v
    obtain ⟨j,z,y,v,q,e⟩:=h.mate s.e top p
    have :=v.clean s.e idx
    have eq:=(Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c).1
    refine go y ⟨q,by unfold D;omega⟩
      ⟨h.cutX s.e (by omega) v e,CrestPass.kept s.toSize h.f (by omega) (by omega),
       (eq _ (by omega)).mpr h.q0,(eq _ (by omega)).mpr h.q,?_,
       fun z l u=>(eq _ (by omega)).mpr (h.mid _ l u),fun q=>h.last q.1.1,?_,
       (eq _ (by omega)).mpr h.pin,fun g=>(eq _ (by omega)).mpr (h.edge g),?_⟩
    · unfold Narrow.even
      rw [popEq (Q:=CrestPass.hole a P)]
      · exact h.d
      intro j l u;exact not_congr (eq _ (by omega))
    · rw [eq _ (by omega),eq _ (by omega)];exact h.tip
    intro j l u g;rw [eq _ (by omega),eq _ (by omega)];exact h.pair _ l u g

end Ledge
open Ledge Narrow
theorem ledge (s : Bounds a c k n) (f:Room a c (3*a) P)
    (idx:1≤i ∧ i<n ∧ (i%2=1 ∨ i=n-2 ∧ P (4*a)))
    (q:∀ z,z<k+n → (P (3*a+z) ↔ z≠n))
    (endp:P (4*a) ↔ ¬P (3*a+(k+n)))
    (top:∀ z,4*a<z → (P z ↔ z<4*a+n ∧ z≠4*a+i)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have q0:P (3*a) :=(q 0 (by omega)).mpr (by omega)
  have q1:=(q 1 (by omega)).mpr (by omega)
  have mid (z) (l:n<z) (u:z<k+n):=(q z u).mpr (by omega)
  have d:Narrow.even a P := by
    unfold Narrow.even
    rw [Gap.add _ (by omega:1≤k+n) (by omega:a+1≥k+n)]
    have v:pop (CrestPass.hole a P) 1 (k+n)=1 := by
      apply popSingle (x:=n) (by omega) (by omega)
      · unfold CrestPass.hole;rw [q _ (by omega)];omega
      intro z l u p;unfold CrestPass.hole at p;rw [q z u] at p;omega
    have w:pop (CrestPass.hole a P) (k+n) (a+1)=1 := by
      by_cases h:P (4*a)
      · apply popSingle (x:=k+n) (by omega) (by omega) (endp.mp h)
        intro z l u p
        by_cases g:z=k+n
        · exact g
        exact False.elim (p (by rwa [show 3*a+z=4*a by omega]))
      apply popSingle (x:=a) (by omega) (by omega) (by unfold CrestPass.hole;rwa [show 3*a+a=4*a by omega])
      intro z l u p
      by_cases g:z=a
      · exact g
      exact False.elim (h (endp.mpr (by rw [←show z=k+n by omega];exact p)))
    rw [v,w]
  by_cases j:i=1
  · refine xEven s f q0 q1 ?_ ?_ d ?_
    · intro z p;by_cases l:z≤4*a
      · exact .inl l
      have :=(top _ (by omega)).mp p;omega
    · rw [Tandem.stripCount P (Nat.le_refl _) (by omega:4*a+2≤4*a+n) (by omega)]
      · omega
      intro z l u;rw [top z (by omega)];omega
    rw [pop0 (fun z l u p=>p (mid z l (by omega)))];omega
  let r:=if i%2=1 then i else n-1
  have b:3≤r ∧ r<n ∧ r%2=1 ∧ (r=i ∨ r=n-1 ∧ i=n-2) :=by unfold r;split <;> omega
  refine Frame.loss (i:=i) (r:=r) s ⟨⟨b,?_,?_⟩,f,q0,q1,d,mid,fun p=>((q n (by omega)).mp p) rfl,
    endp,(q r (by omega)).mpr (by omega),?_,?_⟩
  · intro z p;by_cases l:z≤4*a
    · exact .inl l
    exact .inr ((top z (by omega)).mp p)
  · intro j t v;have :=v.clean s.e b
    rw [top _ (by omega),top _ (by omega)];omega
  · intro g;unfold r at g;rcases idx.2.2 with o|h
    · exact False.elim (g (ite_eq_left o))
    exact h.2
  intro j l u _;rw [q _ (by omega),q _ (by omega)];omega
#print axioms ledge
end
end Screen.Coast
