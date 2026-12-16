module

public import UniqueCFT.Lattice.Transfer.ProxySquare
public import UniqueCFT.Entropy.Transfer.FormPair

/-!
# Two-sided observables of the unpinned finite cube

The same amplitudes give the bilinear insertion and the reflection
norms of both residuals. The near matrix is arbitrary and real.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Entropy Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Matrix.Norms.L2Operator

abbrev noPattern : Pattern (∅ : Finset PlaneSite) := default

namespace Layout

variable {n : ℕ} {U M : Finset PlaneSite} {Z : Finset ↥(box n)}
    (L : Layout n ∅ U ∅ M) (hZ : Z ⊆ upper n)

def freeWave (Z : Finset ↥(box n)) (m : Pattern M) (z : Pattern Z) : Pattern U → ℝ :=
  L.wave noPattern m z noPattern

def freeMass (m : Pattern M) (u : Pattern U) : ℝ := planePinnedTable L.pins noPattern u noPattern m

theorem freeWave_pos (m : Pattern M) (z : Pattern Z) (u : Pattern U) (hZ : Z ⊆ upper n) :
    0 < L.freeWave Z m z u := L.wave_pos noPattern hZ _ _ _ _

theorem freeMass_pos (m : Pattern M) (u : Pattern U) : 0 < L.freeMass m u :=
  L.table_pos noPattern u noPattern m

theorem freeMass_eq (m : Pattern M) (u : Pattern U) :
    L.freeMass m u = pair (planeBoxLaw n) U M u m := empty_table _ _ _ _ _

theorem total_freeMass : ∑ m, ∑ u, L.freeMass m u = 1 := by
  simp_rw [freeMass_eq]
  exact Finset.sum_comm.trans (sum_pair _ _ _)

theorem freeWave_sum (Z : Finset ↥(box n)) (m : Pattern M) (u : Pattern U) :
    ∑ z, L.freeWave Z m z u = Real.sqrt (L.freeMass m u) :=
  L.sum_shellAmplitude noPattern m u noPattern Z

include hZ

theorem average_two (f : Pattern M → Pattern Z → Pattern Z → Pattern U → ℝ) :
    DSS.average (boxJ n) 0 (fun σ => f (readPlane n M σ) (readPattern Z σ)
      (readPattern Z (reverse n σ)) (readPlane n U σ)) =
      ∑ m, ∑ z, ∑ t, ∑ u, L.freeWave Z m z u * L.freeWave Z m t u * f m z t u := by
  have he := boxAverage_paired L.pins noPattern (fun m (_ : Pattern (∅ : Finset PlaneSite))
    z t u => f m z t u)
  rw [empty_average] at he
  simp only [Fintype.sum_unique] at he
  refine he.trans ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [freeWave, freeWave, wave, wave, L.shellAmplitude_mul noPattern _ hZ]
  exact congrArg (fun v => pairedMass L.pins noPattern m z t u v * f m z t u)
    (Subsingleton.elim _ noPattern)

theorem shellNorm {F : Pattern M → Pattern U → Pattern Z → ℝ}
    (hf : ∀ m u z, |F m u z| ≤ 1) :
    squareMass (shellVector (L.freeWave Z) F) ≤ 1 :=
  shellVector_bound (fun m z u => L.freeWave_pos m z u hZ) (L.freeWave_sum Z) L.freeMass_pos
    L.total_freeMass hf

theorem planeNorm {f : Pattern U → Pattern M → ℝ} (hf : ∀ u m, |f u m| ≤ 1) :
    squareMass (planeVector L.freeMass f) ≤ 1 := by
  rw [← shellVector_plane (L.freeWave_sum Z) f]
  exact L.shellNorm hZ (fun _ _ _ => hf _ _)

theorem residual_square (F : Pattern Z → ℝ) (f : Pattern U → Pattern M → ℝ) :
    squareMass (shellVector (L.freeWave Z) (fun _ _ => F) - planeVector L.freeMass f) =
      DSS.average (boxJ n) 0 (fun σ =>
        (F (readPattern Z σ) - f (readPlane n U σ) (readPlane n M σ)) *
        (F (readPattern Z (reverse n σ)) - f (readPlane n U σ) (readPlane n M σ))) := by
  rw [squareMass_difference (L.freeWave_sum Z)]
  exact (L.average_two hZ (fun m z t u => (F z - f u m) * (F t - f u m))).symm

theorem insertion_shell (B : Matrix (Pattern U) (Pattern U) ℝ) (F G : Pattern Z → ℝ) :
    matrixPair B (shellVector (L.freeWave Z) (fun _ _ => F))
      (shellVector (L.freeWave Z) (fun _ _ => G)) =
      DSS.average (boxJ n) 0 (fun σ =>
        F (readPattern Z σ) * L.proxy noPattern B Z σ * G (readPattern Z (reverse n σ))) := by
  rw [matrixPair_shell B (fun m z u => L.freeWave_pos m z u hZ)]
  have hv (σ : BoxConfig n) : readPlane n ∅ σ = noPattern := Subsingleton.elim _ _
  simp only [proxy, hv]
  exact (L.average_two hZ (fun m z t _ =>
    F z * insertion B (L.freeWave Z m z) (L.freeWave Z m t) * G t)).symm

omit hZ in
theorem insertion_plane (B : Matrix (Pattern U) (Pattern U) ℝ)
    (f g : Pattern U → Pattern M → ℝ) :
    matrixPair B (planeVector L.freeMass f) (planeVector L.freeMass g) =
      DSS.average (boxJ n) 0 (fun σ => f (readPlane n U σ) (readPlane n M σ) *
        Transfer.insertAt (planeBoxLaw n) M
          (B * Matrix.diagonal (fun i => g i (readPlane n M σ))) (planeBoxRead σ)) := by
  rw [matrixPair_plane B L.freeMass_pos]
  simp only [freeMass_eq, show L.freeMass =
    fun m u => pair (planeBoxLaw n) U M u m from funext fun m => funext (L.freeMass_eq m)]
  exact (free_average_record (n := n) (M := M) (U := U)
    (fun m u => f u m * vacuumAction (B * Matrix.diagonal (fun i => g i m))
      (fun i => pair (planeBoxLaw n) U M i m) u)).symm

end Layout
end UniqueCFT.Record
end
