module

public import Proof.FlankUse
public import Proof.Trellis
public import Proof.Orchestra
public import Proof.Choice

@[expose] public section

namespace Thin.Fold

structure Cap (r m : Int) where
  l : Int
  h : Int
  low : 0≤l
  gap : m-r-4≤l
  endL : l<m-r
  endR : r≤h
  close : h≤r+1
  high : h≤m-2
  odd : (h-l)%2=1

structure Design (r m a : Int) where
  height : 6≤r
  lower : r+3≤m
  upper : m≤2*r
  colour : 0≤a
  shade : a≤1
  L : Door r
  R : Door r
  lp : L.p=a
  rp : R.p=(a+m)%2
  T : Cap r m
  B : Cap r m
  reach : 2≤T.l
  extra : m-r-2≤T.l
  far : T.h=m-2 → m=r+3 ∧ r%2=0
  roomB : B.h≤m-3
  topL : T.l%2=L.u
  topR : (m-1-T.h)%2=R.u
  botL : B.l%2=L.v
  botR : (m-1-B.h)%2=R.v
  packed : T.h-T.l+1+(B.h-B.l+1)≤2*r
  delta : T.l+T.h+2=B.l+B.h ∨ B.l+B.h+2=T.l+T.h
  front : a=0 → r+3<m → L.u=1
  end' : a=1 → L.v=r%2
  tight : m=r+3 → a=0 ∧ L.u=0 ∧ L.v=(r+1)%2
  E : Wire
  net : Net r m a L.e R.e E

variable {r m a : Int}

theorem design (h : 6≤r) (low : r+3≤m) (high : m≤2*r) (l : 0≤a) (u : a≤1)
    (third : m=r+3 → a=0) : Nonempty (Design r m a) := by
  have P : Params r (2*r+1-m) a := ⟨h,by omega,by omega,l,u,by intro;omega⟩
  obtain ⟨i,j,e,f,d⟩ := P.ready
  obtain ⟨c,ci,cj,cb,ct⟩ := d.left.clock
  obtain ⟨y,yi,yj,yb,yt⟩ := d.right.clock
  have three : m=r+3 → i=0 ∧ j=(r+1)%2 := fun _ => d.third (by omega)
  obtain ⟨A,B,C,D,al,ar,ah,bl,bh,bt,bc,cl,cr,ch,dl,dh,dt,pa,pb,pc,pd,fit,z⟩ :=
    choose r m i j h low high d.left.top d.left.top' d.left.bot d.left.bot' three
      (fun _ => d.fourth (by omega))
  obtain ⟨E,F⟩ := netOf (r:=r) (m:=m) (a:=a) d.whole
  let T : Cap r m := ⟨A,B,by omega,by omega,ah,bl,bh,bt,by omega⟩
  let U : Cap r m := ⟨C,D,cl,cr,ch,dl,dh,by omega,by omega⟩
  let X : Door r := ⟨a,i,j,e,c,h,d.left,ci,cj,cb,ct⟩
  let Y : Door r := ⟨_,_,_,f,y,h,d.right,yi,yj,yb,yt⟩
  exact ⟨⟨h,low,high,l,u,X,Y,rfl,show (a+1-(2*r+1-m))%2=(a+m)%2 by omega,
    T,U,al,ar,bc,dt,pa,show (m-1-B)%2=(i+1-(2*r+1-m))%2 by omega,
    pc,show (m-1-D)%2=(j+1-(2*r+1-m))%2 by omega,fit,z,
    fun p _ => d.first p (by omega),d.second,fun w => ⟨third w,three w⟩,E,F⟩⟩

namespace Design
variable (D : Design r m a)

def left : Flank r m a D.L := ⟨0,2*r,0,2*r+1,D.lower,D.upper,D.colour,D.shade,
  .inl ⟨rfl,rfl,rfl,rfl,D.lp⟩⟩

def right : Flank r m a D.R := ⟨m-1,m,m,m-2*r-1,D.lower,D.upper,D.colour,D.shade,
  .inr ⟨rfl,rfl,rfl,rfl,D.rp⟩⟩

include D

theorem room : Room r m a :=
  ⟨by have := D.height;omega,by have := D.height;have := D.lower;omega,D.upper,D.colour,D.shade⟩

theorem sizes : 6≤r ∧ r+3≤m ∧ m≤2*r := ⟨D.height,D.lower,D.upper⟩

theorem large : 9≤m := by have := D.sizes;omega

end Design
end Thin.Fold
