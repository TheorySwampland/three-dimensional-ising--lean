module

public import StressTensor.IsingIII.EvenPair.Radial.Basic
public import StressTensor.Shear.Projection
public import UniqueCFT.Conformal.Radial.ParityInsertion
public import UniqueCFT.Conformal.Radial.EvenGap
public import UniqueCFT.Conformal.Radial.Vacuum

/-! The zeroth radial component is the actual mean of the local
reading. Spin parity is preserved at each center and on each level. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open UniqueCFT.Radial UniqueCFT.Signed UniqueCFT.Coupling MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

theorem pack_spin (X : Point 2) (r : ℝ) (f : Ambient μ) :
    spin hμ (pack hμ hs X r f) = pack hμ hs X r (spinLp hμ f) := by
  change spin hμ (shell hs r (shiftLp hμ (-X) f)) =
    shell hs r (shiftLp hμ (-X) (spinLp hμ f))
  rw [Shear.shell_spin, spinLp_shift]

theorem component_spin (d : ℝ) (x : Space μ) :
    spin hμ (component hcf.1 d x) = component hcf.1 d (spin hμ x) :=
  Shear.component_spin hμ hcf d x

theorem pack_inner (X : Point 2) (r : ℝ) (f : Ambient μ) (v : Space μ) :
    ⟪pack hμ hs X r f, v⟫ = ⟪f, place hμ hs X r v.val⟫ := by
  rw [pack_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← (place hμ hs X r).inner_map_map, place_unplace]

theorem pack_mean (X : Point 2) (r : ℝ) (f : Ambient μ) :
    (∫ ω, (pack hμ hs X r f).val ω ∂μ.toMeasure) = ∫ ω, f ω ∂μ.toMeasure := by
  rw [mean_vacuum, pack_inner, integral_vector f]
  congr 1

include hμ in
theorem vacuum_mode : Mode hcf.1 0 (vacuum μ) := by
  intro t _
  rw [mul_zero, Real.exp_zero, one_smul]
  apply ext_inner_left ℝ
  intro x
  rw [← S_symmetric hμ hcf, ← mean_vacuum, mean_S, mean_vacuum]

include hμ in
theorem component_zero (x : Space μ) :
    component hcf.1 0 x = (∫ ω, x.val ω ∂μ.toMeasure) • vacuum μ := by
  have he := (component_mode hμ hcf 0 x).constant hμ
  rw [mean_vacuum, component_inner, component_self _ (vacuum_mode hμ hcf)] at he
  rw [mean_vacuum]
  apply Subtype.ext
  apply Lp.ext
  refine he.trans ?_
  filter_upwards [Lp.coeFn_smul ⟪x,vacuum μ⟫ (vacuum μ).val,
    Lp.coeFn_const 2 μ.toMeasure (1:ℝ)] with ω hw hv
  change ⟪x,vacuum μ⟫ = (⟪x,vacuum μ⟫ • (vacuum μ).val : Ambient μ) ω
  rw [hw, Pi.smul_apply, smul_eq_mul]
  change _ = _ * Lp.const 2 μ.toMeasure (1 : ℝ) ω
  rw [hv, Function.const_apply, mul_one]

theorem component_zero_pack (X : Point 2) (r : ℝ) (f : Ambient μ) :
    component hcf.1 0 (pack hμ hcf.1 X r f) =
      (∫ ω, f ω ∂μ.toMeasure) • vacuum μ := by
  rw [component_zero hμ hcf, pack_mean]

theorem component_even_gap (hd : 0 < d) (hd' : d < 2 * Δ) (x : Space μ)
    (hx : UniqueCFT.Radial.Even hμ x) : component hcf.1 d x = 0 := by
  have hm := component_mode hμ hcf d x
  have he : UniqueCFT.Radial.Even hμ (component hcf.1 d x) := by
    rw [UniqueCFT.Radial.Even, component_spin hμ hcf, show spin hμ x = x from hx]
  exact hm.parity_gap hμ he (hm.mean_zero hd) 0 (.inl rfl) (fun _ => by rwa [add_zero])

theorem component_parity (hd : 0 < d) (hd' : d < 2 * Δ) (x : Space μ) :
    spin hμ (component hcf.1 d x) = -component hcf.1 d x := by
  have he : UniqueCFT.Radial.Even hμ (spin hμ x + x) := by
    rw [UniqueCFT.Radial.Even, map_add, spin_twice, add_comm]
  have hz := component_even_gap hμ hcf hd hd' _ he
  rw [map_add, ← component_spin hμ hcf] at hz
  exact eq_neg_of_add_eq_zero_left hz

end StressTensor.IsingIII.EvenPair.Radial
end
