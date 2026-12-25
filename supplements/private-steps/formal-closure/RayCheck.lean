module

public import RayTables

/-! Explicit proof trees. Only the soundness theorem of the checker is used by clients. -/

@[expose] public section
noncomputable section
namespace PrivateCover.Full.Finite
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def treesAA : List Tree := [
  .rows,
  .rows,
  (.split ⟨2,142,1,51,0,false⟩ [(169,(.split ⟨1,58,2,139,0,false⟩ [(39,(.pack [169,142,39,58])),(53,(.pack [169,142,53,58]))]))]),
  .rows,
  (.split ⟨1,58,2,135,0,false⟩ [(53,(.split ⟨2,142,1,51,0,false⟩ [(165,(.split ⟨0,46,1,53,2,false⟩ [(147,(.pack [165,142,147,58])),(141,(.split ⟨0,46,2,141,1,true⟩ [])),(163,(.pack [142,45,163,58]))]))]))]),
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  (.split ⟨1,90,2,135,0,false⟩ [(85,(.split ⟨2,198,1,83,0,false⟩ [(15,(.pack [90,15,198,85])),(141,(.pack [90,141,198,85]))]))]),
  .rows,
  .rows,
  .rows]

theorem checkedAA : batch aa (zoom 2 1 2 1) treesAA = true := by
  decide +kernel

def treesAB : List Tree := [
  (.split ⟨0,46,1,51,2,false⟩ [(77,(.split ⟨0,46,2,77,1,true⟩ [(172,(.split ⟨1,58,2,204,0,false⟩ [(39,(.pack [39,172,78,58])),(53,(.pack [53,172,78,58]))]))])),(141,(.split ⟨1,58,2,204,0,false⟩ [(39,(.pack [141,39,78,58])),(53,(.pack [141,53,78,58]))]))]),
  (.split ⟨0,46,2,92,1,false⟩ [(53,.rows),(57,.rows)]),
  (.split ⟨1,58,0,45,2,false⟩ []),
  (.split ⟨1,26,0,13,2,false⟩ []),
  .rows,
  .rows,
  (.split ⟨0,14,2,196,1,false⟩ [(25,(.split ⟨0,14,1,25,2,true⟩ [(7,(.split ⟨0,14,1,25,2,false⟩ [(69,(.split ⟨0,14,2,69,1,true⟩ [(140,.rows)])),(133,(.split ⟨1,26,0,7,2,false⟩ [(76,.rows),(140,(.split ⟨2,70,0,140,1,true⟩ [(69,.rows)]))]))]))])),(21,(.split ⟨0,14,1,21,2,false⟩ []))]),
  (.split ⟨0,14,1,19,2,false⟩ [(69,(.split ⟨0,14,2,84,1,false⟩ [(25,(.split ⟨0,14,1,25,2,true⟩ [(7,(.split ⟨0,14,2,69,1,true⟩ [(28,(.split ⟨2,70,0,28,1,false⟩ [(81,(.pack [81,13,70,26])),(11,.rows)]))]))]))]))]),
  .rows]

theorem checkedAB : batch ab (zoom 2 1 1 2) treesAB = true := by
  decide +kernel

def treesBB : List Tree := [
  (.split ⟨0,38,1,56,2,false⟩ [(69,(.split ⟨0,38,2,69,1,true⟩ [(164,.rows)])),(133,(.split ⟨1,42,2,196,0,false⟩ [(49,(.pack [42,133,49,70])),(52,(.pack [42,52,133,70]))]))]),
  (.split ⟨2,70,1,56,0,false⟩ [(13,(.split ⟨1,42,2,76,0,false⟩ [(49,(.pack [42,49,13,70])),(52,(.pack [42,52,13,70]))]))]),
  (.split ⟨1,42,2,84,0,false⟩ [(49,(.split ⟨2,70,1,56,0,false⟩ [(21,(.split ⟨0,38,1,49,2,false⟩ [(88,(.pack [37,42,88,70])),(28,(.pack [37,42,28,70])),(69,(.split ⟨0,38,2,69,1,true⟩ []))]))]))]),
  (.split ⟨0,38,1,56,2,false⟩ [(13,(.split ⟨0,38,2,13,1,true⟩ [(164,(.split ⟨1,42,0,37,2,false⟩ [(28,.rows),(152,(.pack [42,164,13,152]))]))])),(133,(.split ⟨0,38,2,140,1,false⟩ [(49,(.split ⟨1,42,0,37,2,false⟩ [(28,(.pack [42,133,49,28])),(152,(.pack [42,133,49,152]))])),(41,(.split ⟨0,38,1,41,2,true⟩ [(52,(.pack [52,41,133,14]))]))]))]),
  .rows,
  (.split ⟨1,42,2,148,0,false⟩ [(49,(.split ⟨2,22,1,56,0,false⟩ [(164,(.pack [42,164,49,22])),(133,(.pack [42,133,49,22]))]))]),
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows,
  .rows]

theorem checkedBB : batch bb (zoom 1 2 1 2) treesBB = true := by
  decide +kernel

end PrivateCover.Full.Finite
