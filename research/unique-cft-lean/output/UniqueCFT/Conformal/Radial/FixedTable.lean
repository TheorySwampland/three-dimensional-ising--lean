module

public import UniqueCFT.Conformal.Radial.AverageMap
public import UniqueCFT.Conformal.Radial.Expansion
public import UniqueCFT.Analysis.Scaling.Constant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A stationary table can only retain the degree-three coefficient.
When that projected coordinate sums to zero, the whole table limit
vanishes. The other levels need no symmetry or nondegeneracy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : ℕ} {x : F} {hs : IsScaleCovariant μ Δ}

theorem LowModes.stationary_zero (M : LowModes hs) (hb : 1 < b)
    {v : ℝ → F} (hz : 3 ∈ M.levels → v 3 = 0)
    (h : Tendsto (fun n : ℕ => x - ∑ d ∈ M.levels, ((b^n:ℕ):ℝ)^(3-d) • v d)
      atTop (𝓝 0)) : x = 0 := by
  let c := v ∘ Function.invFun (rate b)
  have hc : Scaling.Expansion (M.bases b) (fun _ => x) c := by
    refine h.congr fun n => ?_
    simp only [bases,Finset.sum_image (rate_injective hb).injOn]
    simp only [c,Function.comp_apply,Function.leftInverse_invFun (rate_injective hb) _,rate_pow]
  apply hc.constant_zero (M.bases_one hb)
  intro h₁
  obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp h₁
  have he : rate b 3 = 1 := by simp [rate]
  have hd' : d = 3 := rate_injective hb (hde.trans he.symm)
  subst d
  unfold c
  rw [← he,Function.comp_apply,Function.leftInverse_invFun (rate_injective hb)]
  exact hz hd

namespace LocalFunctional

variable [CompleteSpace F] (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem fixed_table (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    {w : ℕ → Space μ} (hw : Decays w)
    (h₀ : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      (packetRadius i)^(3:ℝ) • component hcf.1 3 (w i)) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => x - h.table hμ hcf.1 (b^n) w) atTop (𝓝 0)) :
    x = 0 := by
  obtain ⟨M,hM⟩ := projected_modes hμ hcf
  have hr : 0 < ρ/5 := by positivity
  obtain ⟨A⟩ := h.averages hμ hcf hp (S_contDiffOn hμ hcf) hr (by linarith) M
  refine M.stationary_zero hb (v := A.total w) ?_ ?_
  · intro hd
    obtain ⟨Z,hZ⟩ := A.average_map hr hd (congrFun hM 3)
    have hv := (Z.continuous.tendsto 0).comp h₀
    simp only [Function.comp_def,map_zero,map_sum,map_smul,← hZ] at hv
    exact tendsto_nhds_unique (A.summable hw hd).hasSum.tendsto_sum_nat hv
  · have he := (A.table_limit hcf hr (by linarith) hw).comp
      (tendsto_pow_atTop_atTop_of_one_lt hb)
    simpa only [Function.comp_apply,sub_add_sub_cancel,zero_add] using ht.add he

end LocalFunctional
end UniqueCFT.Radial
end
