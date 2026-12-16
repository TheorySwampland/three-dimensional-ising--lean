module

public import UniqueCFT.Conformal.Radial.Sum
public import UniqueCFT.Conformal.Radial.Coordinate
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Positivity

/-! The volume coefficient is a continuous linear map of a single
projected coordinate. Normalized finite grid operators converge on
every vector of the sphere space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional.Averages

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Rigidity.Quadrature
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ d : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {h : LocalFunctional μ F ρ} {M : LowModes hs} (A : h.Averages hμ M r)

private theorem normalized_limit {u : ℕ → F} {y : F} {C : ℝ}
    (hu : ∀ N : ℕ, 0 < N → ‖u N - (N:ℝ)^3 • y‖ ≤ C/(N:ℝ)) :
    Tendsto (fun N : ℕ => ((N:ℝ)^3)⁻¹ • u N) atTop (𝓝 y) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn := one_le_pow₀ hp (n := 3)
  have he : 0 < (N:ℝ)^3 := zero_lt_one.trans_le hn
  rw [dist_eq_norm,← inv_smul_smul₀ he.ne' y,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans (hu N hN)

theorem average_map (hr : 0 < r) (hd : d ∈ M.levels) (he : M.part d = component hs d) :
    ∃ Z : Space μ →L[ℝ] F, ∀ w, A.value d w = Z (component hs d w) := by
  choose T hT using fun c => h.read_linear hμ hs c hr
  let L (N : ℕ) : Space μ →L[ℝ] F :=
    ((N:ℝ)^3)⁻¹ • ∑ i : Fin 3 → Fin N, (r^d)⁻¹ • ((T (node i)).comp (M.part d))
  have ht (w : Space μ) : Tendsto (fun N => L N w) atTop (𝓝 (A.value d w)) := by
    refine (normalized_limit (A.error d hd w)).congr fun N => ?_
    simp only [L,smul_apply,sum_apply,
      ContinuousLinearMap.comp_apply,profile,hT]
  let Z : Space μ →L[ℝ] F := continuousLinearMapOfTendsto L (tendsto_pi_nhds.mpr ht)
  refine ⟨Z,fun w => tendsto_nhds_unique (ht w) ?_⟩
  change Tendsto (fun N => L N w) atTop (𝓝 (A.value d (component hs d w)))
  refine (ht (component hs d w)).congr fun N => ?_
  have hh : M.part d (component hs d w) = M.part d w := by
    rw [← he]
    simpa only [← he] using component_self hs (M.mode d hd w)
  simp only [L,smul_apply,sum_apply,
    ContinuousLinearMap.comp_apply,hh]

end UniqueCFT.Radial.LocalFunctional.Averages
end
