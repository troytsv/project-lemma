import TallReply
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def tuck (a r : Nat) (P : Board) : Board := fun x => P x ∧ x<2*a+r
def above (a r : Nat) (P : Board) := pop (top a P) r a

structure Shelf (a c r m : Nat) (P : Board) : Prop extends Params a c r m where
  bound : ∀ x, P x → x<3*a
  closed : ∀ y, P y → ∀ x, D a c x y → P x
  floor : ∀ i, i<a → P i

structure Stock (a c r m : Nat) (L : List Nat) (P : Board) : Prop extends Shelf a c r m P where
  par : totalB a P%2=0
  diff : L.Nodup
  list : ∀ i, i<a → (T a P i ↔ i∉L)

variable {L : List Nat}

theorem Shelf.stay (s : Shelf a c r m P) (u : a≤x) : Shelf a c r m (cut a c P x) :=
  ⟨s.toParams,fun _ h => s.bound _ h.1,fun y p z d => ⟨s.closed y p.1 z d,fun v => p.2 (D.trans v d)⟩,
    fun i h => ⟨s.floor i h,by unfold D; omega⟩⟩

theorem Shelf.base (s : Shelf a c r m P) : Base a c r m (tuck a r P) := by
  refine ⟨⟨s.toParams,fun _ p => p.2,?_⟩,fun i h => ⟨s.floor i h,by omega⟩⟩
  intro y p x d
  exact ⟨s.closed y p.1 x d,by have := p.2; unfold D at d; omega⟩

theorem tuckB (r : Nat) (h : i<a) : T a (tuck a r P) i ↔ T a P i :=
  and_iff_left (by omega)

theorem tuckTop (a r i) (P : Board) :
    top a (tuck a r P) i ↔ top a P i ∧ i<r :=
  and_congr_right (fun _ => by omega)

theorem Stock.book (s : Stock a c r m L P) : Book a c r m L (tuck a r P) := by
  have d : totalB a (tuck a r P)=totalB a P := popEq (fun _ _ l => tuckB r l)
  exact ⟨⟨s.base,by rw [d,s.par]⟩,s.diff,fun i h => (tuckB r h).trans (s.list _ h)⟩

theorem Stock.low (s : Stock a c r m L P) (v : ∀ i, top a P i → i<r) :
    Book a c r m L P := by
  have e : tuck a r P=P := by
    funext i; apply propext; refine ⟨fun p => p.1,fun p => ⟨p,?_⟩⟩
    have h := p
    by_cases l : i<2*a
    · omega
    obtain ⟨k,rfl⟩ : ∃ k, i=2*a+k := ⟨i-2*a,by omega⟩
    have := v k h; omega
  have := s.book; rwa [e] at this

theorem Stock.skim (s : Stock a c r m L P) (i) :
    Stock a c r m L (cut a c P (2*a+i)) := by
  have f := (keepAB a c i P).2
  have d : totalB a (cut a c P (2*a+i))=totalB a P := popEq (fun j _ k => f j k)
  exact ⟨s.stay (by omega),by rw [d,s.par],s.diff,fun j k => (f _ k).trans (s.list _ k)⟩

theorem Stock.more (s : Stock a c r m L P) (u : i<a) (v : j<a)
    (p : T a P i) (q : T a P j) (d : i≠j) :
    Stock a c r m (i::j::L) (drop2 a c P i j) := by
  have := cutCount i c u p
  have := cutCount j c v ((topMove (c:=c) u v).mpr ⟨q,Ne.symm d⟩)
  have := s.par
  refine ⟨(s.stay (by omega)).stay (by omega),by unfold drop2 duo; omega,?_,?_⟩
  · simp [List.nodup_cons,d,(s.list _ u).mp p,(s.list _ v).mp q,s.diff]
  intro b l
  rw [drop2,Tpair u v l,s.list _ l]
  simp only [List.mem_cons,not_or]
  exact and_comm.trans and_assoc

theorem stocked (s : Params a c r m) (h : Ready a c m P)
    (u : i<a) (v : j<a) (d : i≠j)
    (k : ∀ x, drop2 a c P i j x → x<3*a) :
    Stock a c r m [i,j] (drop2 a c P i j) := by
  have := s.size; have := s.a0
  have e : totalB a P=a := by rw [totalB,popfull (P:=T a P) (fun _ _ g => h.get (by omega)),Nat.sub_zero]
  have := cutCount i c u (show T a P i from h.get (by omega))
  have := cutCount j c v (show T a (cut a c P (a+i)) j from legalB s h u v d)
  refine ⟨⟨s,k,?_,?_⟩,by unfold drop2 duo; omega,by simp [d],?_⟩
  · intro y p x o
    exact ⟨⟨readyClosed h y p.1.1 x o,fun e => p.1.2 (D.trans e o)⟩,fun e => p.2 (D.trans e o)⟩
  · intro y p; exact ⟨⟨h.get (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  intro y b
  have t : T a P y := h.get (by omega)
  rw [drop2,Tpair u v b,and_iff_right t]; simp
end
end Layers
