module

public import Dihedral014.GridInterval014
public import Dihedral014.Grid014Part091

@[expose] public section

namespace Normalized014
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
private theorem piece11904 : Between 11904 11936 :=
  between_checked 11904 32 (by decide +kernel)
private theorem piece11936 : Between 11936 11968 :=
  between_checked 11936 32 (by decide +kernel)
private theorem piece11968 : Between 11968 12000 :=
  between_checked 11968 32 (by decide +kernel)
private theorem piece12000 : Between 12000 12032 :=
  between_checked 12000 32 (by decide +kernel)
theorem grid093 : Between 11904 12032 := (join (join piece11904 piece11936) (join piece11968 piece12000))
end Normalized014
