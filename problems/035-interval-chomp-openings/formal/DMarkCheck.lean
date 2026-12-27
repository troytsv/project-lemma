import DMarkMap
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

variable {p l r : Table} {a : Action} {t f : Nat} {d : Role}

def State.after (s : State) (t : Nat) (d : Role) (a : Action) (b : Bool) (v : Nat) : State :=
  ⟨hop t b s.pos,forbid s.ban d b,needs s.need d b,a.ring b s.hit,
    a.par b s.odd,a.shift b 0 s.front,v⟩

def holds (p : Table) (s : State) := (s.pos=1 ∧ (s.hit=8 ∨ s.old=1)) ∨
    ∃ g, mem p g ∧ g.ban &&& s.ban = g.ban ∧ g.need &&& s.need = g.need ∧
              g.pos=s.pos ∧ g.hit=s.hit ∧ g.odd=s.odd ∧ g.front=s.front ∧ g.old=s.old

def smaller (p : Table) (i : Nat) (s : State) :=
  if i<p.n then
    let g:=p.atIx i
    (g.ban &&& s.ban)==g.ban && (g.need &&& s.need)==g.need && g.pos==s.pos &&
       g.hit==s.hit && g.odd==s.odd && g.front==s.front && g.old==s.old
  else s.pos==1 && (s.hit==8 || s.old==1)

theorem held {s : State} (h : smaller p i s=true) : holds p s := by
  unfold smaller at h;split at h
  · next hi =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact .inr ⟨_,⟨i,hi,rfl⟩,h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
  exact .inl (by simpa only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using h)

def added (a : Action) (b : Bool) (p : Table) (s : State) (v z : Nat) :=
  if a.fresh=true then ∃ i x j, viewed p i s.odd (a.shift b 1 s.front) x=true ∧
    sumRel p.mix j x v z=true else z=v

def one (a : Action) (t f : Nat) (d : Role) (p : Table) (s : State) (b : Bool) (m : Nat) :=
  !Watch.fits s.ban s.need d b ||
   (let y:=hop f b s.old
    if a.fresh then
       let z:=read16 m 1
       let x:=read16 m 3
       viewed p (read16 m 2) s.odd (a.shift b 1 s.front) x &&
          sumRel p.mix (read16 m 4) x y z && smaller p (read16 m 0) (s.after t d a b z)
    else smaller p (read16 m 0) (s.after t d a b y))

theorem oneOk {s : State} {b : Bool}
    (v : one a t f d p s b i=true) (u : Watch.fits s.ban s.need d b=true) :
    ∃ z, added a b p s (hop f b s.old) z ∧ holds p (s.after t d a b z) := by
  simp only [one,u,Bool.not_true,Bool.false_or] at v
  split at v
  · next h =>
      simp only [Bool.and_eq_true] at v
      exact ⟨_,by rw [added,ite_eq_left h];exact ⟨_,_,_,v.1.1,v.1.2⟩, held v.2⟩
  next h => exact ⟨_,by rw [added,ite_eq_right h],held v⟩

def interval (a : Action) (t f : Nat) (d : Role) (p l r : Table) (j n k : Nat) :=
  each (fun i=>
    let s:= p.atIx (n+i)
    let bits:= j >>> (160*i)
    one a t f d l s false bits && one a t f d r s true (bits >>> 80)) (k-n)

def Part (a : Action) (t f : Nat) (d : Role) (p l r : Table) (n k : Nat) :=
  ∀ i, n≤i → i<k → ∀ b, let s := p.atIx i
    Watch.fits s.ban s.need d b=true →
    ∃ z, added a b (if b then r else l) s (hop f b s.old) z ∧
        holds (if b then r else l) (s.after t d a b z)

theorem partOk (v : interval a t f d p l r j n k=true) : Part a t f d p l r n k := by
  intro i u h b
  have r := fromEach v (i:=i-n) (by omega)
  rw [show n+(i-n)=i by omega,Bool.and_eq_true] at r
  cases b
  · exact oneOk r.1
  exact oneOk r.2

theorem together (v : Part a t f d p l r i j) (e : Part a t f d p l r j k) :
    Part a t f d p l r i k := by
  intro x b z;by_cases h : x<j
  · exact v x b h
  exact e x (by omega) z

end
end Current.Lens

