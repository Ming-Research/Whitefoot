import Fixtures.CallPlaces

-- Temporary: where the kernel stops reducing the runs of CallPlaces' probes.
namespace Probe.DiagKernel

open Kernel Probe Probe.Calls Probe.Dedup Probe.CallPlaces

def aggS : Owned := Owned.agg false 0 (Parts.ofList (List.replicate 4 (some (u8 0))))
def a0 : ActId := ([], 0)
def st0 : Store := ({ acts := [a0] } : Store).setRoot (.binding a0 "s") (some (.owned aggS))

example : (Owned.at? aggS [1]).isSome = true := by decide +kernel
example : (Owned.setAt aggS [1] (some (u8 7))).isSome = true := by decide +kernel
example : st0.placeExists ((v a0 "s").below [1]) = true := by decide +kernel
example : (st0.put ((v a0 "s").below [1]) (some (.owned (u8 7)))).isSome = true := by decide +kernel
example : natOf (u64v 2) = 2 := by decide +kernel
example : (Machine.start loopCode : Machine Pt).strands.length = 1 := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 0) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 1) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 2) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 3) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 4) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 5) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 6) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 7) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 8) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 9) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 10) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 11) []).isSome = true := by decide +kernel
example : (stepBy loopCode envL (nthRoot loopCode envL 12) []).isNone = true := by decide +kernel
example : rootOnly loopCode envL (nthRoot loopCode envL 0) = true := by decide +kernel
example : rootOnly loopCode envL (nthRoot loopCode envL 1) = true := by decide +kernel
example : rootOnly loopCode envL (nthRoot loopCode envL 2) = true := by decide +kernel
example : rootOnly loopCode envL (nthRoot loopCode envL 3) = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 0) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 1) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 2) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 3) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 4) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 5) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 6) []).isSome = true := by decide +kernel
example : (stepBy updCode {} (nthRoot updCode {} 7) []).isSome = true := by decide +kernel
example : rootOnly updCode {} (nthRoot updCode {} 0) = true := by decide +kernel

def isOk : RowResult Pt → Bool
  | .ok .. => true
  | .stuck _ => false

def stA : Store := { acts := [a0] }
example : isOk (execRow {} (Code.rowAt loopCode (0, 0) a0) stA []) = true := by decide +kernel
example : isOk (execRow {} (.write (v a0 "s") (.owned aggS) (.finish (.goto (0, 1)))) stA []) = true := by decide +kernel
example : isOk (execRow {} (.write (v a0 "buf") (.range (v a0 "s") (elemsOf a0)) (.finish (.goto (0, 1)))) stA []) = true := by decide +kernel
example : isOk (execRow {} (.write (v a0 "lo") (u64v 0) (.finish (.goto (0, 1)))) stA []) = true := by decide +kernel
example : isOk (execRow {} (.write (v a0 "lo") (.owned (u8 0)) (.finish (.goto (0, 1)))) stA []) = true := by decide +kernel
example : isOk (execRow {} (Code.rowAt updCode (0, 0) a0) stA []) = true := by decide +kernel
example : isOk (execRow {} (.write (v a0 "s") (.owned (u8 0)) (.finish (.goto (0, 1)))) stA []) = true := by decide +kernel

end Probe.DiagKernel
