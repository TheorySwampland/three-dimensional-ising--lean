module

public import StressTensor.Shear.Matrix.Cluster
public import UniqueCFT.Conformal.Radial.EvenMean
import UniqueCFT.Conformal.Radial.PrimaryTwo
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The magnetic dimension is below one. The magnetic mode is therefore
primary, so the vacuum component of a pair has a fixed scalar normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ r d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {m : Space μ} {z : Point 2}

theorem vacuum_place (x : Point 2) (r : ℝ) :
    place hμ hs x r (vacuum μ).val =ᵐ[μ.toMeasure] fun _ => (1:ℝ) := by
  have h := (move_ae hs (-Real.log r) (vacuum μ).val).trans
    ((sample_preserving hs _).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 μ.toMeasure (1:ℝ)))
  exact (shift_ae hμ x _).trans ((shift_preserving hμ x).quasiMeasurePreserving.ae_eq_comp h)

theorem zero_of_negative (hm : Mode hs d m) (hd : d < 0) : m = 0 := by
  by_contra hn
  have hi := (S hs 1).le_of_opNorm_le (S_contract hs 1) m
  rw [hm _ zero_le_one,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul] at hi
  exact hi.not_gt (lt_mul_of_one_lt_left (norm_pos_iff.mpr hn)
    (Real.one_lt_exp_iff.mpr (by linarith)))

theorem magnetic_primary (hm : Mode hcf.1 Δ m) : Primary hμ hcf.1 Δ m := by
  obtain ⟨K,hK,_⟩ := hcf.2
  have hΔ := (UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK).2
  refine ⟨hm,fun w hw v => ?_⟩
  rw [zero_of_negative hcf.1 hw (by linarith)]
  simp [descendant,fieldAt]

theorem point_two (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (hr : 0 < r) (hb : r ≤ radius z / 2) :
    ⟪point hμ hcf.1 m 0 r,point hμ hcf.1 m z r⟫ = ‖m‖^2 * radius z^(-2*Δ) := by
  have hp := magnetic_primary hμ hcf hm
  have he := scalar_two hμ hcf (x:=0) (y:=z) hp hp hi hr hr
    (by rwa [sub_zero]) (by rwa [sub_zero])
  rw [sub_zero,real_inner_self_eq_norm_sq,Real.mul_rpow hr.le hr.le] at he
  rw [point,point,real_inner_smul_left,real_inner_smul_right,he]
  have h := (Real.rpow_pos_of_pos hr Δ).ne'
  field_simp

theorem pair_vacuum (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (hz : 0 < radius z) :
    ⟪pair hμ hcf.1 m z,vacuum μ⟫ = ‖m‖^2 * radius z^(-2*Δ) := by
  let r := radius z / 4
  rw [pair,Fusion.shell_zero hμ,← point_two hμ hcf hm hi
    (show 0 < r by unfold r; linarith) (by unfold r; linarith),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vacuum_place hμ hcf.1 0 4, packet_ae (point_bounded hμ hcf.1 hm 0 r)
    (point hμ hcf.1 m z r)] with ω ha hb
  rw [Real.inner_apply,Real.inner_apply,ha,one_mul]
  exact hb

end StressTensor.Shear.Element
end
