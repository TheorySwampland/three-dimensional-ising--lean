module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Parity
public import UniqueCFT.Conformal.Radial.TurnAction
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import StressTensor.Shear.Fusion.Probe
import Mathlib.Tactic.Ring

/-! Half turns act on a constant charge through its free coordinate.
The contracted coordinate contributes the same sign twice. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {u : Space μ} {χ : RealTest}

theorem turn_half (k l : Fin 3) (v : Space μ) :
    turn hμ k l (Real.pi/2) v = reflect hμ (axis k) (reflect hμ (axis l) v) := by
  have hn : planeNormal k l (Real.pi/2) = (-1 : ℝ) • axis k := by simp [planeNormal]
  rw [turn_apply, hn, reflect_normal_smul hμ _ (by norm_num)]

/-- A single half turn suffices. Neither of its two factors has to act
by a prescribed sign on the current. -/
theorem moment_half (hJ : ∀ i j, Mode hs d (J i j)) {k l : Fin 3} (hkl : k < l)
    (hr : ∀ i j, turn hμ k l (Real.pi/2) (J i j) =
      ((if i = k ∨ i = l then -1 else 1 : ℝ) * (if j = k ∨ j = l then -1 else 1 : ℝ)) • J i j)
    (hu : ∀ v, reflect hμ v u = u) (hχ : Cutoff χ) (s r : ℝ) (G : Ambient μ) (j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r)
        (reflectLp hμ (axis l) (reflectLp hμ (axis k) G)) (fun _ => 1) j =
      (if j = k ∨ j = l then -1 else 1 : ℝ) *
        moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) G (fun _ => 1) j := by
  have hm (v : Space μ) (c : ℝ) (x : Point 2) :
      insertAt hμ hs d (c • v) x s = c • insertAt hμ hs d v x s := by
    rw [insertAt, insertAt, Submodule.coe_smul_of_tower, map_smul, smul_comm]
  simp only [moment, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let B := fun x => bind (insertAt hμ hs d (J i j) x s)
    (insertAt hμ hs Δ u 0 r) G * partialTest i χ x
  have hv (v : Point 2) (A : Point 2 → ℝ) :
      (∫ x, (A ∘ (mirror v).motion) x) = ∫ x, A x :=
    (Shear.Fusion.rigid_volume (mirror v)).integral_comp
      (mirror v).motion.toMeasurableEquiv.measurableEmbedding A
  rw [← hv (axis k) B, ← hv (axis l) (B ∘ (mirror (axis k)).motion), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h₁ := bind_insert_reflect hμ hs (hJ i j) (axis l) x s
    (insertAt hμ hs Δ u 0 r) (reflectLp hμ (axis l) (reflectLp hμ (axis k) G))
  have h₂ := bind_insert_reflect hμ hs ((hJ i j).reflect_mode hμ (axis l)) (axis k)
    ((mirror (axis l)).motion x) s (insertAt hμ hs Δ u 0 r) (reflectLp hμ (axis k) G)
  rw [reflectLp_twice, insert_reflect, hu, mirror_zero] at h₁
  rw [reflectLp_twice, insert_reflect, hu, mirror_zero, ← turn_half, hr, hm,
    bind_smul_left (insert_bounded hμ hs (hJ i j) _ _)] at h₂
  dsimp only [B, Function.comp_apply]
  rw [← h₁, ← h₂, hχ.partial_axis, hχ.partial_axis]
  by_cases hik : i = k
  · have hil : i ≠ l := hik ▸ hkl.ne
    rw [ite_eq_left (Or.inl hik : i = k ∨ i = l), ite_eq_left hik, ite_eq_right hil]
    ring
  by_cases hil : i = l
  · rw [ite_eq_left (Or.inr hil : i = k ∨ i = l), ite_eq_right hik, ite_eq_left hil]
    ring
  rw [ite_eq_right (not_or.mpr ⟨hik, hil⟩), ite_eq_right hik, ite_eq_right hil]
  ring

end StressTensor.IsingIII.RadialSpin.Odd
end
