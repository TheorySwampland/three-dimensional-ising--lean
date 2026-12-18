module

public import StressTensor.Shear.Matrix.Vacuum
public import StressTensor.Shear.Matrix.Continuous
public import StressTensor.ParityBridge.Vacuum
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The two limits in the identity-channel argument. A regular branch
has zero rescaled limit. In a collision branch the long radial transfer
keeps only the vacuum part of the magnetic pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter UniqueCFT.Radial StressTensor.Shear StressTensor.ParityBridge
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ b : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x y m : Space μ} {l : List (Point 2)} {z v : Point 2}

theorem regular_branch (hΔ : 0 < Δ) (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) (hn : 0 ∉ l) (hl : l.Nodup)
    (hz : z ≠ 0) (hz' : z ∉ l) (v : Point 2) :
    Tendsto (fun r : ℝ => r ^ (2*Δ) * Element.matrix hμ hcf.1 x y m ((z+r • v)::l))
      (𝓝[>] 0) (𝓝 0) := by
  let q : ℝ → Config 2 (l.length + 1) := fun r => Fin.cons (z + r • v) l.get
  have he (r : ℝ) : List.ofFn (q r) = (z+r • v)::l := by
    simp only [q,List.ofFn_cons,List.ofFn_get]
  have h0 : List.ofFn (q 0) = z::l := by rw [he,zero_smul,add_zero]
  have hq : Function.Injective (q 0) := by
    rw [← List.nodup_ofFn,h0,List.nodup_cons]
    exact ⟨hz',hl⟩
  have hp : ∀ i, q 0 i ≠ 0 := by
    rw [← List.forall_mem_ofFn_iff (f := q 0) (P := fun z => z ≠ 0),h0,List.forall_mem_cons]
    exact ⟨hz,fun _ h heq => hn (heq ▸ h)⟩
  have hc : Continuous q := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const.add (continuous_id.smul continuous_const)
    | succ i => exact continuous_const
  have ht := (Element.continuous hμ hcf hx hy hm hq hp).tendsto.comp (hc.tendsto 0)
  have hr : Tendsto (fun r : ℝ => r ^ (2*Δ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const_nhds_zero (mul_pos two_pos hΔ))
  have hh := hr.mul (tendsto_nhdsWithin_of_tendsto_nhds ht)
  rw [zero_mul] at hh
  refine hh.congr fun r => ?_
  rw [Function.comp_apply,he]

theorem vacuum_branch (hm : Mode hcf.1 Δ m) (hi : ∀ w, reflect hμ w m = m)
    (hv : radius v = 1) (hb : 0 < b) (H : Space μ →L[ℝ] ℝ) :
    Tendsto (fun r : ℝ => H (S hcf.1 (-Real.log (4*r/b)) (Element.pair hμ hcf.1 m v)))
      (𝓝[>] 0) (𝓝 (‖m‖^2 * H (vacuum μ))) := by
  have hr : Tendsto (fun r : ℝ => 4*r/b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have he : Tendsto (fun r : ℝ => 4*r/b) (𝓝 0) (𝓝 (4*0/b)) :=
        ((tendsto_id (x := 𝓝 0)).const_mul 4).div_const b
      simpa only [mul_zero,zero_div] using he
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_pos (mul_pos (by norm_num) hr) hb
  have ht := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hr)
  have h := (H.continuous.tendsto _).comp
    ((transfer_vacuum hμ hcf (Element.pair hμ hcf.1 m v)).comp ht)
  rw [mean_vacuum,Element.pair_vacuum hμ hcf hm hi (hv.trans_gt one_pos),
    hv,Real.one_rpow,mul_one,map_smul,smul_eq_mul] at h
  exact h

end StressTensor.Cone
end
