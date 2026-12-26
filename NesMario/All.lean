/-
  Aggregator module: imports **every** module in the `NesMario` library so that a single
  build typechecks all of it.

  Why this exists.  Parallel worktrees added modules that nothing imported
  (`Bounds/Dispatch`, `Bounds/DispatchRam`, `Bounds/RamPc`, `Bounds/Door`, `Bounds/Jump`,
  `Proofs/GenAxioms`, `Proofs/GenBus`, `Proofs/GenExec`, `Proofs/GenProj`,
  `Endgame/Frontier`, `Endgame/L4DP`, `Endgame/Ramp84`).  Lake only builds what the
  requested target transitively imports, so `lake build` reported "Build completed
  successfully" while those files were never typechecked — a `sorry` or a broken proof
  there would have gone unnoticed.  `tools.AllGate` imports this module, so the default
  `lake build` now covers the whole library.

  Keep this list complete when adding a module.
-/
import NesMario.Machine
import NesMario.Ppu
import NesMario.Cpu
import NesMario.Nes
import NesMario.Rom
import NesMario.Frame
import NesMario.Smb
import NesMario.Proofs.Basic
import NesMario.Proofs.Boundary
import NesMario.Proofs.Cong
import NesMario.Proofs.CpuRam
import NesMario.Proofs.Reach
import NesMario.Proofs.NonInterference
import NesMario.Proofs.Stage1
import NesMario.Proofs.Stage2
import NesMario.Proofs.StepCong
import NesMario.Proofs.StepCongPpu
import NesMario.Proofs.GenAxioms
import NesMario.Proofs.GenBus
import NesMario.Proofs.GenExec
import NesMario.Proofs.GenProj
import NesMario.Fast.Model
import NesMario.Gen.Basic
import NesMario.Gen.Exec
import NesMario.Gen.Ops
import NesMario.Gen.Run
import NesMario.Gen.Micro
import NesMario.Bounds.Accel
import NesMario.Bounds.Assembled
import NesMario.Bounds.Coverage
import NesMario.Bounds.Blocks
import NesMario.Bounds.Column
import NesMario.Bounds.Dispatch
import NesMario.Bounds.DispatchRam
import NesMario.Bounds.CallGraph
import NesMario.Bounds.Hcov
import NesMario.Bounds.IndexWriters
import NesMario.Bounds.RamPcRefine
import NesMario.Bounds.StackDiscipline
import NesMario.Bounds.StackPage
import NesMario.Bounds.WriterEntry
import NesMario.Bounds.WriterObligation
import NesMario.Bounds.ZeroPage
import NesMario.Bounds.Door
import NesMario.Bounds.EightFour
import NesMario.Bounds.EndLevel
import NesMario.Bounds.Handoff
import NesMario.Bounds.Jump
import NesMario.Bounds.Level
import NesMario.Bounds.Load
import NesMario.Bounds.Parser
import NesMario.Bounds.Physics
import NesMario.Bounds.RamPc
import NesMario.Bounds.Route
import NesMario.Bounds.RouteGraph
import NesMario.Bounds.RoutePathBounds
import NesMario.Bounds.AllAreaDecode
import NesMario.Bounds.AllPaths
import NesMario.Bounds.SkeletonPaths
import NesMario.Bounds.VineAndPathBridge
import NesMario.Bounds.RouteDomain
import NesMario.Bounds.RouteHeight
import NesMario.Bounds.RouteSegment
import NesMario.Bounds.RouteCpu
import NesMario.Bounds.RouteFrame
import NesMario.Bounds.RouteBlock
import NesMario.Bounds.RouteOnePlayer
import NesMario.Proofs.Fetch
import NesMario.Proofs.CpuStack
import NesMario.Proofs.CpuStatus
import NesMario.Proofs.CpuFields
import NesMario.Proofs.CpuRegs
import NesMario.Proofs.RouteRmw
import NesMario.Proofs.RouteExec
import NesMario.Proofs.RouteControl
import NesMario.Proofs.RouteBranch
import NesMario.Proofs.RouteExtra
import NesMario.Proofs.RouteBody
import NesMario.Proofs.RouteLinear
import NesMario.Static.Cfg
import NesMario.Static.CfgLinear
import NesMario.Static.CfgBranch
import NesMario.Static.CfgJump
import NesMario.Static.CfgStep
import NesMario.Static.HdynRefute
import NesMario.Static.RouteStoreCensus
import NesMario.Static.StackShape
import NesMario.Proofs.NmiDiscipline
import NesMario.Proofs.StackInv
import NesMario.Proofs.EffectiveAddr
import NesMario.Static.DispatchCert
import NesMario.Proofs.StackStepClosure
import NesMario.Proofs.DispatchGuards
import NesMario.Proofs.DispatchClosure
import NesMario.Proofs.IndirectSafety
import NesMario.Proofs.ModeDispatchGuards
import NesMario.Proofs.ModeStateClosure
import NesMario.Proofs.PointerAndIndexInv
import NesMario.Proofs.GlobalNoAceBridge
import NesMario.Proofs.Boot
import NesMario.Proofs.PrgM
import NesMario.Proofs.Prg
import NesMario.Proofs.BootSmb
import NesMario.Proofs.BootRoute
import NesMario.Bounds.Scenery
import NesMario.Bounds.Timer
import NesMario.Endgame.Axe
import NesMario.Endgame.Dilation
import NesMario.Endgame.FinalRoom
import NesMario.Endgame.Frontier
import NesMario.Endgame.Horizontal
import NesMario.Endgame.L4DP
import NesMario.Endgame.Prune
import NesMario.Endgame.Ramp84
import NesMario.Endgame.Room4
import NesMario.Endgame.Room4Ramp
import NesMario.Endgame.Room4Dispatch
import NesMario.Endgame.Room4DispatchInduction
import NesMario.Endgame.Room4EntryState
import NesMario.Endgame.Room4EntryOnly
import NesMario.Endgame.Room4ClosureBridge
import NesMario.Endgame.Room4IndirectElim
import NesMario.Endgame.Room4Simulation
import NesMario.Endgame.Room4SpeedLaw
import NesMario.Endgame.Room4WaterStep
import NesMario.Endgame.Room4XPhysics
import NesMario.Endgame.WaterRoom
import NesMario.Endgame.Room279
import NesMario.Endgame.FinalRoomCert
import NesMario.Endgame.Vertical
import NesMario.Endgame.Room42Warp
import NesMario.Endgame.Room42Cert
import NesMario.Endgame.Room42Main
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.Room84Early
import NesMario.Endgame.Room84EarlyCert
import NesMario.Endgame.Room84Soundness
import NesMario.Endgame.RemainingRooms
import NesMario.Endgame.Task0CastleWalk
import NesMario.Bounds.HeadlineV2
import NesMario.Bounds.HeadlineV3
