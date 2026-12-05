import OMAReductions.R_oeis_a401688_R1
import Mathlib

/-!
# A401688, step R1.H2: the finite congruence cover

The reduction R1 already proves this covering statement by the Chinese remainder theorem
(`isolate`, packaged as `covering_holds`): each unselected offset gets a fresh large prime
divisor, while the selected offsets stay coprime to the slope.
-/

theorem OMA.solution : OMA.R_oeis_a401688_R1.H2 :=
  OMA.R_oeis_a401688_R1.covering_holds
