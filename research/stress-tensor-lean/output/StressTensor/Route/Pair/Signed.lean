module
public import StressTensor.Route.Pair.Shift
public import StressTensor.Mirror.Orientation

/-! An axial magnetic pair at unit separation determines the sign of
the oriented exterior test for every fixed lattice template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open Joint (ShellData MagneticFamily)
open Primary.Frame (plus minus)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {ρ t σ : ℝ} {w : ℝ → Lp ℝ 2 μ.toMeasure}

namespace Pair

abbrev center (a : ℕ → ℝ) (j : ℕ) := axis (⌊1 / a j⌋₊ : ℤ)

theorem signed (r : Realization ν p a μ) (h : ℕ) {F : ℕ → SpinConfiguration → ℝ}
    (hf : ∀ k, SpinLocal (box (max 1 k)) (F k))
    {y : Lp ℝ 2 μ.toMeasure} (ht : t ≤ ρ) (hρ : 0 < ρ) (hsep : 2*ρ < 1)
    (hp : 0 < σ * ⟪w ρ,y⟫)
    (hl : Tendsto (fun j => (z (a j) : ℝ)^2 • Kernel.forecast r (center a) ρ j
      (Kernel.lift r j (Mirror.reading ν ((hf ⌊t / a j⌋₊).shift (center a j)))))
      atTop (𝓝 (bulkMap μ y)))
    (hn : ∀ (j k : ℕ), 1 ≤ ⌊ρ / a j⌋₊ → h ≤ ⌊ρ / a j⌋₊ → k ≤ ⌊ρ / a j⌋₊ →
      2 * (⌊ρ / a j⌋₊ + 1) ≤ ⌊1 / a j⌋₊ →
      0 ≤ ⟪Kernel.lift r j (Mirror.forecast ν (hf h) (ρ / a j)),
        Kernel.forecast r (center a) ρ j
          (Kernel.lift r j (Mirror.reading ν ((hf k).shift (center a j))))⟫) :
    Mirror.SignedTest r (hf h) w σ := by
  refine ⟨ρ, y, _, hρ, hl, hp, ?_⟩
  filter_upwards [eventually_inside r.limit.1 hρ 1, eventually_inside r.limit.1 hρ h,
    eventually_separated r.limit.1 hρ hsep] with j hr hh hd
  rw [Mirror.relative, real_inner_smul_left, real_inner_smul_right]
  refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (sq_nonneg _) ?_)
  exact hn j _ hr hh (Nat.floor_mono (div_le_div_of_nonneg_right ht (r.limit.1.1 j).le)) hd

end Pair

theorem signed_test_J (r : Realization ν p a μ) (hc : Kernel.Cubic r)
    (hv : MagneticFamily ν p μ z D.magnetic) (h : ℕ)
    (ht : 0 < t) (hρ : 4*t ≤ 1/8)
    (hp : 0 < σ * ⟪w (1/8),
      D.pairForecast (UniqueCFT.Radial.axis 2) (UniqueCFT.Radial.axis 0) t (1/8) -
      D.pairForecast (UniqueCFT.Radial.axis 2) (UniqueCFT.Radial.axis 1) t (1/8)⟫) :
    Mirror.SignedTest r (J_box h) w σ := by
  have hh := UniqueCFT.tendsto_floor_distance r.limit.1 ht (v := fun _ => t) tendsto_const_nhds
  refine Pair.signed (t := t) (z := z) r h (F := fun k => J k 0) J_box
    (by linarith) (by norm_num) (by norm_num) hp ?_ ?_
  · exact tendsto_shift_J r hc hv (Pair.unit_axis r.limit.1) hh ht hρ
  intro j k hr hj hk hd
  rw [inner_J r (N := ⌊1 / a j⌋₊) rfl hr hj hk hd]
  exact axial_nonneg ν (by omega) h k

theorem signed_test_Jface (r : Realization ν p a μ) (hc : Kernel.Cubic r)
    (hv : MagneticFamily ν p μ z D.magnetic) (h : ℕ)
    (ht : 0 < t) (hρ : 4*(Real.sqrt 2*t) ≤ 1/8)
    (hp : 0 < σ * ⟪w (1/8),
      D.pairForecast (UniqueCFT.Radial.axis 2) plus (Real.sqrt 2*t) (1/8) -
      D.pairForecast (UniqueCFT.Radial.axis 2) minus (Real.sqrt 2*t) (1/8)⟫) :
    Mirror.SignedTest r (Jface_box h) w σ := by
  have hh := UniqueCFT.tendsto_floor_distance r.limit.1 ht (v := fun _ => t) tendsto_const_nhds
  have hu : t ≤ Real.sqrt 2 * t :=
    le_mul_of_one_le_left ht.le (Real.one_le_sqrt.mpr (by norm_num))
  refine Pair.signed (t := t) (z := z) r h (F := fun k => Jface k 0) Jface_box
    (by linarith) (by norm_num) (by norm_num) hp ?_ ?_
  · exact tendsto_shift_Jface r hc hv (Pair.unit_axis r.limit.1) hh ht hρ
  intro j k hr hj hk hd
  rw [inner_Jface r (N := ⌊1 / a j⌋₊) rfl hr hj hk hd]
  exact face_nonneg ν (by omega) h k

end StressTensor.Route
end
