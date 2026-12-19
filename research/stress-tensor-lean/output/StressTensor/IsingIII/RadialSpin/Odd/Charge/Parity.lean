module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Reflection
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import StressTensor.Shear.Fusion.Probe
import Mathlib.Tactic.Ring

/-! Spin reversal acts on both insertions in a charge. A coordinate
reflection acts on the differentiated cutoff as well, cancelling
the sign on the contracted current index. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d ε : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {u : Space μ} {χ : RealTest}

private theorem negative (v : Space μ) (d : ℝ) (x : Point 2) (s : ℝ) :
    insertAt hμ hs d (-v) x s = -insertAt hμ hs d v x s := by
  rw [insertAt, insertAt, Submodule.coe_neg, map_neg, smul_neg]

private theorem multiple (v : Space μ) (d c : ℝ) (x : Point 2) (s : ℝ) :
    insertAt hμ hs d (c • v) x s = c • insertAt hμ hs d v x s := by
  rw [insertAt, insertAt, Submodule.coe_smul_of_tower, map_smul, smul_comm]

theorem moment_spin (hJ : ∀ i j, Mode hs d (J i j))
    (ho : ∀ i j, spin hμ (J i j) = -J i j) (hu : spin hμ u = -u)
    (s r : ℝ) (χ : RealTest) (G : Ambient μ) (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (spinLp hμ G) w j =
      moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) G w j := by
  unfold moment
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  have hb := insert_bounded hμ hs (hJ i j) x s
  have he := bind_insert_spin hμ hs (hJ i j) x s (insertAt hμ hs Δ u 0 r) (spinLp hμ G)
  rw [ho, negative, insert_spin, hu, negative, spinLp_twice, bind_neg_left hb,
    bind_neg_middle hb, neg_neg] at he
  exact congrArg (· * (w x * partialTest i χ x)) he.symm

theorem rotation_spin (hJ : ∀ i j, Mode hs d (J i j))
    (ho : ∀ i j, spin hμ (J i j) = -J i j) (hu : spin hμ u = -u)
    (s r : ℝ) (χ : RealTest) (G : Ambient μ) (i j : Fin 3) :
    Odd.rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (spinLp hμ G) i j =
      Odd.rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) G i j := by
  simp only [Odd.rotation, moment_spin hμ hs hJ ho hu]

theorem moment_axis (hJ : OddCurrent hμ hs ε J)
    (hu : ∀ v, reflect hμ v u = u) (hχ : Cutoff χ) (s r : ℝ)
    (G : Ambient μ) (j k : Fin 3) :
    moment hμ hs 3 J s χ (insertAt hμ hs Δ u 0 r) (reflectLp hμ (axis k) G) (fun _ => 1) j =
      (ε * (if k = j then -1 else 1 : ℝ)) *
        moment hμ hs 3 J s χ (insertAt hμ hs Δ u 0 r) G (fun _ => 1) j := by
  let v := axis k
  let F := insertAt hμ hs Δ u 0 r
  simp only [moment, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let B := fun x => bind (insertAt hμ hs 3 (J i j) x s) F G * partialTest i χ x
  have hm : (∫ x, (B ∘ (mirror v).motion) x) = ∫ x, B x :=
    (Shear.Fusion.rigid_volume (mirror v)).integral_comp
      (mirror v).motion.toMeasurableEquiv.measurableEmbedding B
  rw [← hm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := bind_insert_reflect hμ hs (hJ.mode i j) (axis k) x s
    (insertAt hμ hs Δ u 0 r) (reflectLp hμ (axis k) G)
  rw [reflectLp_twice, insert_reflect, hu, mirror_zero, hJ.mirror, multiple,
    bind_smul_left (insert_bounded hμ hs (hJ.mode i j) _ _)] at he
  dsimp only [B, F, v, Function.comp_apply]
  rw [← he, hχ.partial_axis]
  by_cases hi : k = i <;> simp only [hi, eq_comm (a := i) (b := k), ite_true, ite_false] <;> ring

end StressTensor.IsingIII.RadialSpin.Odd
end
