import SecureRow
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}

def inBand (l u i : Nat) : Nat := if l≤i ∧ i<u then 1 else 0

theorem popLoss {l u : Nat} (h : u≤a) (v : i<a) (p : T a P i) :
    pop (T a (cut a c P (a+i))) l u+inBand l u i=pop (T a P) l u := by
  unfold inBand
  split
  · exact losePop h p (by omega) (by omega)
  rw [keepPop h v (by omega),Nat.add_zero]

theorem popDiff {l u : Nat} (h : u≤a) (v : i<a) (b : j<a) (p : T a P i)
    (q : T a P j) (d : i≠j) :
    pop (T a (duo a c P (a+i) (a+j))) l u+inBand l u i+inBand l u j=pop (T a P) l u := by
  unfold duo
  rw [Nat.add_right_comm, popLoss h b ((topMove v b).mpr ⟨q,Ne.symm d⟩),popLoss h v p]

theorem popLe {l u : Nat} : pop P l u≤u-l := by
  induction u with
  | zero => simp [pop]
  | succ u ih =>
    have := digit P u
    rw [pop]; split <;> omega


def room (a m r : Nat) (P : Board) := r≤2*m + pop (T a P) m r

theorem room.pick (w : room a m r P) (l : 3*m≤r) (k : 6≤m) :
    ∃ j, m≤j ∧ j+1<edge r m ∧ T a P j := by
  unfold room at w
  unfold edge
  have := Gap.add (T a P) (l:=m) (j:=r+3-m) (r:=r) (by omega) (by omega)
  have := popLe (P:=T a P) (l:=r+3-m) (u:=r)
  obtain ⟨i,d,b,p⟩ := popPoint (show pop (T a P) m (r+3-m)≠0 by omega)
  exact ⟨i,d,by omega,p⟩

theorem room.after (s : Params a c r m) (h : 0<centers a m r P) (v : i<a)
    (p : T a P i) (q : T a P 0) (d : i≠0) :
    room a m r (duo a c P (a+i) (a+0)) := by
  have := s.size
  have e := popDiff (l:=m) (c:=c) s.wide v s.posA p q d
  unfold centers at h
  unfold room
  unfold inBand at e
  split at e <;> split at e <;> omega

structure Pass (a c : Nat) where
  J : Mark
  law : ∀ {r m}, Params a c r m → J=off ∨ 3*m≤r ∧ Veil a c r m J

def plain (a c : Nat) : Pass a c := ⟨off,fun _ => .inl rfl⟩

theorem Pass.fresh (σ : Pass a c) (f : Base a c r m P) : ¬σ.J P := by
  rcases σ.law f.toParams with e|⟨_,s⟩
  · rw [e]; exact id
  exact s.fresh f.four

theorem Pass.foot (σ : Pass a c) (s : Deck a c r m P) (n : endRow a P)
    (b : room a m r P) (g : Loss a c off P) : Loss a c σ.J P := by
  rcases σ.law s.toParams with e|⟨h,t⟩
  · rw [e]; exact g
  obtain ⟨j,d,k,p⟩ := b.pick h t.large
  exact (t.fullRow s.toBase n).2 s.par
    ⟨((full (s.flat n) (by rw [s.down,s.a0])).mp g).2.1, .inr (t.core p d k)⟩

theorem Pass.early (σ : Pass a c) (f : Base a c r m P) (l : x≤r)
    (u : losesAfter a c P x) : failed a c σ.J P x := by
  rcases σ.law f.toParams with e|⟨_,s⟩
  · rw [e]; exact u
  exact s.early f l u

theorem Pass.attack (σ : Pass a c) (f : Base a c r m P) (d : 0<x) (u : x<m) :
    Loss a c σ.J (cut a c P x) ↔ Loss a c off (cut a c P x) := by
  rcases σ.law f.toParams with e|⟨_,s⟩
  · rw [e]
  exact s.attack f d u

theorem Pass.hit (σ : Pass a c) (s : Base a c r m P) (n : endRow a P) (h : x≤r)
    (e : pair a r P x) (f : T a P 0) :
    Loss a c σ.J (cut a c P x) := by
  obtain ⟨d,u⟩ := pair.ext s.toParams h e
  exact (σ.attack s d u).mpr (s.hit n h e f)

theorem Pass.zero (σ : Pass a c) (s : Deck a c r m P) (h : T a P 0) :
    failed a c σ.J P (a+0) := by
  rcases σ.law s.toParams with e|⟨_,t⟩
  · rw [e]; exact s.zero h
  intro k
  have := (t.fullRow (s.up (x:=a+0) (by omega)) s.no0).1 k
  have := cutCount 0 c s.posA h
  have := s.par
  omega

theorem Pass.late (σ : Pass a c) (f : Base a c r m P) (d : r<x) (u : x<a)
    (l : j≤r) (g : x≤j+r) (b : left a P j%2=0)
    (z : j≤x-m ∨ ∀ k, top a P k → k<m)
    (guard : j<edge r m) : failed a c σ.J P x := by
  rcases σ.law f.toParams with e|⟨_,s⟩
  · rw [e]; exact f.clearLate d u l g b z
  exact s.late f d u l g b z (.inl guard)

theorem Pass.center (σ : Pass a c) (f : Base a c r m P) (d : r<x) (u : x<a)
    (q : 0<centers a m r P) (z : ∀ k, top a P k → k<m) : failed a c σ.J P x := by
  have := f.length
  rcases σ.law f.toParams with e|⟨h,s⟩
  · rw [e]
    obtain ⟨j,g,b,t⟩ := popPoint (show pop (T a P) m r≠0 by unfold centers at q; omega)
    exact f.center d u g b t (.inr z)
  obtain ⟨j,g,b,t⟩ := room.pick (P:=P) (a:=a)
    (by unfold room; unfold centers at q; omega) h s.large
  have := s.coord
  by_cases v : left a P j%2=0
  · exact s.late f d u (by omega) (by omega) v (.inr z) (.inl (by omega))
  have e : left a P (j+1)=left a P j+1 := by
    rw [left,pop,ite_eq_left (Nat.zero_le j),bit1 t]; rfl
  exact s.late (j:=j+1) f d u (by omega) (by omega) (by omega) (.inr z) (.inl b)

end
end Layers
