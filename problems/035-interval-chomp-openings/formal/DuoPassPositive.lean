import DuoPassStrand
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

variable {l u : Nat}

/-- The free cells above P are independent. A move on P either removes all of
them immediately, or admits a reply on P removing every possible survivor. -/
theorem positive (lo : ∀ x, P x → x<l) (width : u≤l+a)
    (w : inside l u W) (e : pop W l u%2=0)
    (base : Loss a c off P)
    (clearAll : ∀ x, P x → (∃ z, l≤z ∧ z<u ∧ ¬D a c x z) →
      ∃ y, cut a c P x y ∧ (∀ z, l≤z → z<u → D a c x z ∨ D a c y z) ∧
        Loss a c off (duo a c P x y)) :
    Loss a c off (augment P W) := by
  apply carry lo width w e _ (by omega)
  intro V k _ x p
  by_cases h : ∃ z, l≤z ∧ z<u ∧ ¬D a c x z
  · obtain ⟨y,q,t,d⟩ := clearAll _ p h
    exact clearing k t q d
  have eq : cut a c (augment P V) x=cut a c P x := by
    funext y; apply propext
    refine ⟨?_,fun d => ⟨.inl d.1,d.2⟩⟩
    rintro ⟨m,d⟩
    rcases m with g|g
    · exact ⟨g,d⟩
    exact False.elim (h ⟨y,(k y g).1,(k y g).2,d⟩)
  rw [eq]; exact fun t => (recursion.mp base).2 ⟨x,p,t⟩

def loose (a c i : Nat) := board a c i i 1 i nil nil

def ground (a c i : Nat) : Board :=
  fun x => x<5*a ∧ Physical.Board a c x ∧ x≠4*a+i

def puncture (a c i j : Nat) := cut a c (ground a c i) (3*a+j)
def extra (a i b : Nat) : Board := fun z => 5*a+1≤z ∧ z<5*a+i ∧ z≠5*a+b

theorem extraEven (v : slot m i) (u : 1≤b) (h : b<i) :
    pop (extra a i b) (5*a+1) (5*a+i)%2=0 := by
  let V : Board := fun _ => True
  have d := popDrop (P:=V) (Q:=extra a i b) (x:=5*a+b) (l:=5*a+1) (r:=5*a+i)
    (by omega) (by omega) trivial (by
      intro z l t; simp [extra,l,t,V])
  rw [popfull (fun _ _ _ => trivial)] at d
  unfold slot at v
  omega

theorem looseHold (s : Params a c r m) (v : slot m i) (u : 4≤i) :
    hold a c (loose a c i) := by
  have := s.length; have := s.cm; have := s.away
  unfold slot at v
  unfold hold Front loose board nil
  refine ⟨?_,?_,?_⟩
  · intro x p
    rcases p with g|g|g
    · exact g.2.1
    · rw [show x=2*a+(x-2*a) by omega]; exact fullAfter (complete s) (by omega) _
    simp at g
  · intro x l k; exact .inl ⟨by omega,k,by omega,by omega⟩
  intro y p x k d
  by_cases z : x=y
  · rwa [z]
  unfold D at d
  rcases p with g|g|g
  · exact .inl ⟨by omega,k,by omega,by omega⟩
  · exact .inl ⟨by omega,k,by omega,by omega⟩
  simp at g

theorem punctureShape (s : Params a c r m) (v : slot m i) (u : i<j) (h : j<m)
    (l : 1≤b) (d : b<i) :
    duo a c (loose a c i) (3*a+j) (5*a+b) =
    augment (puncture a c i j) (extra a i b) := by
  have := s.length; have := s.cm; have := s.away
  unfold slot at v
  funext z; apply propext
  unfold duo loose board nil augment puncture ground extra cut D
  by_cases p : Physical.Board a c z <;> simp [p] <;> constructor <;> intro <;> omega

#print axioms positive
#print axioms extraEven
#print axioms punctureShape

end
end Screen.DuoPass

