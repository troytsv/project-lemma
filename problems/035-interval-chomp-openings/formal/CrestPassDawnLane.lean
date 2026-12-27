import CrestPassDawnLate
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
namespace Dawn


structure Band (a c k i j : Nat) (P : Board) : Prop extends Rail a c k P where
  low : ∀ t, 1≤t → t<a → (P (3*a+t) ↔ t≠j ∧ t≠i)
  hsOdd : hs a P%2=1

theorem lane (s : Bounds a c k m) (h : Desk a c 1 P) (l : 2≤j) (u : j≤3)
    (w : j<i) (b : i<a) : Band a c k i j (duo a c P (3*a+i) (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+i) (3*a+j)
  have f : Room a c (3*a) P:=⟨h.f.toReady,fun x l u=>h.f.haveAt _ l (by omega)⟩
  have r : Rail a c k R:=by
    refine ⟨kept s.toSize f (by omega) (by omega),
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨(h.small _ (by omega)).mpr rfl,by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
    intro x p v
    have :=h.stop _ p.1.1;have :=p.2;unfold D at this
    obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le v
    by_cases b : y<3
    · have :=(h.small y b).mp p.1.1;omega
    omega
  have low (t) (d : 1≤t) (e : t<a) : R (3*a+t) ↔ t≠j ∧ t≠i := by
    unfold R;rw [duo_eq,and_iff_right (h.f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  refine ⟨r,low,?_⟩
  change hs a R%2=1
  unfold hs
  rw [grow _ (by omega),bit1 (show hole a R a by intro p;have :=r.top _ p (by omega);omega),
    Incline.double (i:=j) (x:=i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro t l u;rw [CrestPass.hole,low _ l u];omega)]

theorem laneTail (s : Bounds a c k m) (l : 2≤j) (u : j<i) (w : i≤m) (P : Board) :
    ys a k (duo a c P (3*a+i) (3*a+j))=pop P (4*a+k+i+1) (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  refine Eq.trans ?_ (leftTail s P (by omega : 1≤i) w)
  apply popEq;intro t l u;unfold cut;apply and_iff_left_of_imp;intro v
  have :=v.2;unfold D at this ⊢;omega

theorem lane3 (s : Bounds a c k m) (g : EvenY a c k m) (t : Last a c k m)
    (u : Last3 a c k m) (h : Band a c k i 3 P) (l : 4≤i) (b : i≤m)
    (e : ys a k P%2=0) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine rise3 (I:=Late a i) s g t u h.toRail h.hsOdd
    (fun j l u=>(h.low _ (by omega) (by omega)).mpr (by omega))
    (fun p=>((h.low _ (by omega) (by omega)).mp p).1 rfl) e h.low ?_
    (fun _ h v=>stop3 s h l b v) (fun _ v=>(v _ (by omega) (by omega)).mpr (by omega))
  intro P Q v sub ke j l u
  rw [←v _ l u]
  exact ⟨sub _,ke _ (by omega)⟩

theorem lane2 (s : Bounds a c k m) (g : EvenY a c k m) (t : Last a c k m)
    (h : Band a c k i 2 P) (l : 4≤i) (b : i≤m)
    (e : ys a k P%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  refine bright s g t ⟨h.toRail,fun p=>((h.low _ (by omega) (by omega)).mp p).1 rfl,h.hsOdd,e⟩
    ⟨fun j l u=>(h.low _ (by omega) (by omega)).mpr (by omega),
    3,⟨by omega,by omega,(h.low _ (by omega) (by omega)).mpr (by omega),?_⟩,.inl rfl⟩
  intro j l u p;have :=(h.low _ (by omega) (by omega)).mp p;omega

#print axioms lane2
#print axioms lane3
end Dawn

end
end Screen.DuoPass.FifthHigh
