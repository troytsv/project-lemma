import EightJetBook
import EightJetLayout
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


def colors : List Nat := [255,207,63,15]

def full (r k : Nat) : Seed := ⟨2047,r,k,1⟩

def reply (i : Nat) := if i<11 then 3 else 5

def probe (r i : Nat) : Bool :=
  let v := (full r 0).remove i
  let w := reply i
  (v.hit && (decide (i<6) || fire v.l v.r 1)) ||
    (decide (5≤i) && v.atI w && decide (v.remove w ∈ startKeys))

theorem probeOK (p : r∈colors) (l : i<15 ∨ i=25) : probe r i := by
  have val : (colors.all fun r=>every (probe r) 15 && probe r 25)=true := by decide +kernel
  have v := List.all_eq_true.mp val _ p
  rw [Bool.and_eq_true] at v
  rcases l with q|rfl
  · exact get v.1 q
  exact v.2

theorem mainQuiet (p : r∈colors) (k : Nat) : (full r k).hit=false := by
  have t : (colors.all fun r=> !fire 2047 r 0 && !fire 2047 r 1)=true := by decide +kernel
  have v := List.all_eq_true.mp t _ p
  rw [Bool.and_eq_true] at v
  simp only [Bool.not_eq_true'] at v
  by_cases l:k=0
  · subst k;exact v.1
  change fire 2047 r k=false
  simpa [fire,l] using v.2

theorem shortcut (p : r∈colors) (l : i<15 ∨ i=25) (k : Nat) :
    let v := (full r k).remove i
    v.hit ∨ (5≤i ∧ v.atI (reply i) ∧ Known book countKeys (v.remove (reply i))) := by
  have test := probeOK p l
  simp only [probe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  dsimp only
  rcases test with ⟨v,w⟩|⟨⟨e,w⟩,m⟩
  · left
    rcases w with e|w
    · simpa [Seed.remove,full,Nat.mod_one,show i<11 by omega,show i-5=0 by omega] using v
    have eq : ∀ z,fire ((full r 0).remove i).l ((full r 0).remove i).r z=true := by
      intro z;by_cases a:z=0
      · have zero : ((full r 0).remove i).k=0 := by
          unfold Seed.remove full
          by_cases t:i<11
          · simp [t]
          rcases l with r|rfl
          · rw [ite_eq_right t,ite_eq_left (by omega)]
          rfl
        unfold Seed.hit at v;rw [zero] at v;rwa [a]
      simpa [fire,a] using w
    have lo : ((full r k).remove i).l=((full r 0).remove i).l ∧
        ((full r k).remove i).r=((full r 0).remove i).r := by
      unfold Seed.remove full;split <;> first | exact ⟨rfl,rfl⟩ | split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩
    unfold Seed.hit;rw [lo.1,lo.2];apply eq
  right
  have u : reply i<6 := by unfold reply;split <;>omega
  have x : ((full r k).remove i).atI (reply i)=((full r 0).remove i).atI (reply i) ∧
      ((full r k).remove i).remove (reply i)=((full r 0).remove i).remove (reply i) := by
    rw [Seed.atI,Seed.atI,ite_eq_left (by omega : reply i<11),ite_eq_left (by omega : reply i<11)]
    simp only [Seed.remove,full,ite_eq_left (by omega : reply i<11),show reply i-5=0 by omega,
      Nat.pow_zero,Nat.mod_one]
    split <;> first | exact ⟨rfl,rfl⟩ | split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩
  exact ⟨e,x.1.trans w,x.2.symm ▸ beginOK _ m⟩

#print axioms shortcut

def mate (i : Nat) := if i%2=1 then i+1 else i-1

theorem pairing (p : r∈colors) (l : 15≤i) (w : i<19) (k : Nat) (b : (full r k).atI i) :
    ((full r k).remove i).atI (mate i) ∧
    ∃ t,t∈colors ∧ ((full r k).remove i).remove (mate i)=full t k := by
  have test : (colors.all fun r=>every (fun j=>
    let v := full r 0
    let y := v.remove (j+15)
    !v.atI (j+15) || (y.atI (mate (j+15)) &&
      colors.any fun t=>decide (y.remove (mate (j+15))=full t 0))) 4)=true := by decide +kernel
  have rule := get (List.all_eq_true.mp test _ p) (i:=i-15) (by omega)
  have u : 15≤mate i ∧ mate i<19 := by unfold mate;split <;> omega
  rw [show i-15+15=i by omega] at rule
  simp only [Seed.atI,Seed.remove,full,ite_eq_right (by omega : ¬i<11),ite_eq_left w,
    ite_eq_right (by omega : ¬mate i<11),ite_eq_left u.2] at rule b ⊢
  simp only [b,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,Seed.mk.injEq] at rule
  obtain ⟨v,t,m,_,q,_⟩:=rule
  exact ⟨v,t,m,by rw [q]⟩

theorem twelve (l : 19≤i) (w : i<25) :
    ((full 255 63).remove i).atI 16 ∧ Known book countKeys (((full 255 63).remove i).remove 16) := by
  have test : every (fun j=>
    let z := (full 255 63).remove (j+19)
    z.atI 16 && decide (z.remove 16 ∈ startKeys)) 6=true := by decide +kernel
  have v := get test (i:=i-19) (by omega)
  rw [show i-19+19=i by omega] at v
  rw [Bool.and_eq_true] at v;exact ⟨v.1,beginOK _ (of_decide_eq_true v.2)⟩

#print axioms pairing
#print axioms twelve

def neat (r : Nat) (a : Nat) (P : Board) := read a P=full r (digits P (a+5) 6)
def below (a j : Nat) (P : Board) := ∀ z,P z → z<a-1+j
def top (a j : Nat) (P : Board) :=
  read a P=full 255 63 ∧ (∀ z,a+5≤z → z<a+11 → P z) ∧ pop P (2*a-1+(j-7)) (2*a-1+j)%2=0

structure Position (a j : Nat) (P : Board) : Prop where
  lo : 12≤j
  hi : j≤a-12
  gap : ∀ z,P z → z<a-12 ∨ a-3≤z
  missing : ¬P (j-1)
  bound : ∀ z,P z → z<a-1+j ∨ 2*a-1+(j-7)≤z ∧ z<2*a-1+j
  ready : ∃ r,r∈colors ∧ neat r a P
  even : pop P (a+5) (a-1+j)%2=0
  phase : below a j P ∨ top a j P

theorem evenPrefix (h : x≤y) (w : y≤z) (b : ∀ i,x≤i → i<y → P i) :
    pop P x z=(y-x)+pop P y z := by
  induction w with
  | refl =>rw [pop0 (l:=y) (by intros;omega),popfull b,Nat.add_zero]
  | @step k v ih =>
    rw [pop,pop,ite_eq_left (show y≤k from v),ite_eq_left (Nat.le_trans h v),ih,Nat.add_assoc]

theorem Target.start (ha : 31≤a) (o : a%2=1) (p : Target a j P) : Position a j P := by
  have :=p.lo;have :=p.hi
  have center : core a P%2=1 := by
    have b := popDrop (P:=fun _ => True) (Q:=P) (x:=j-1)
      (by omega:11≤j-1) (by omega:j-1<a-12) True.intro (by
        intro z l r;rw [p.row _ (by omega)];unfold initial hole;first | omega | simp [show z<a-12 by omega])
    rw [popfull (fun _ _ _=>True.intro)] at b
    unfold core;omega
  have l : digits P 0 11=2047 := by
    rw [digFull (by intro z b;rw [p.row _ (by omega)];unfold initial hole;omega)]
  have m : digits P (a-3) 8=255 := by
    rw [digFull (by
      intro z b
      by_cases t:a-3+z<a-1
      · rw [p.row _ t];unfold initial hole;omega
      exact p.alive _ (by omega) (by omega))]
  have k : digits P (a+5) 6=63 := by
    rw [digFull (fun _ b=>p.alive _ (by omega) (by omega))]
  have rd : read a P=full 255 63 := by rw [read,l,m,k,center];rfl
  refine ⟨p.lo,p.hi,?_,?_,p.bound,⟨255,by decide,by unfold neat;rw [k,rd]⟩,?_,
    .inr ⟨rd,fun _ l r=>p.alive _ (by omega) r,p.evenL⟩⟩
  · intro z q;by_cases e:z<a-1
    · have h:=((p.row z e).mp q).1;exact h
    omega
  · rw [p.row _ (by omega)];simp
  have ev:=p.evenK
  rw [evenPrefix (P:=P) (y:=a+5) (by omega) (by omega)
    (fun _ l r=>p.alive _ l (by omega))] at ev
  rw [show a+5-(a-1)=6 by omega] at ev;omega
#print axioms Target.start

end
end Interval.Eight.Jet

