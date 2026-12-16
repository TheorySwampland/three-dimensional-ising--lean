module

public import UniqueCFT.Model.Report.Null.PosteriorParity
public import UniqueCFT.Lattice.Report.Arc.Divergence
import Mathlib.Tactic.Linarith

/-! A spin-even state at radial energy zero is constant. Its real
posterior section is exactly the same constant table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (level Space spin spinLp spinLp_ae neg_preserving vacuum S
  S_symmetric mean_vacuum mean_S mem_level_iff)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {P : Protocol ν p} {K : Kernel P.menu.A} (hL : Local K R) (h : Realized P μ K)

private theorem vacuum_ae (μ : FieldLaw) :
    ∀ᵐ X ∂μ.toMeasure, (vacuum μ).val X = 1 :=
  Lp.coeFn_const 2 μ.toMeasure (1:ℝ)

private theorem spin_vacuum : spin hμ (vacuum μ) = vacuum μ := by
  apply Subtype.ext
  apply Lp.ext
  refine (spinLp_ae hμ _).trans ?_
  filter_upwards [vacuum_ae μ,(neg_preserving hμ).quasiMeasurePreserving.ae
    (vacuum_ae μ)] with X hX hX'
  exact hX'.trans hX.symm

include hμ in
private theorem S_vacuum (t : ℝ) : S hcf.1 t (vacuum μ) = vacuum μ := by
  apply ext_inner_right ℝ
  intro y
  rw [S_symmetric hμ hcf,real_inner_comm,← mean_vacuum,mean_S,mean_vacuum,real_inner_comm]

theorem zero_even_constant (x : level hcf.1 0) (he : levelSpin hμ hcf 0 x = x) :
    ∃ c : ℝ, ∀ᵐ X ∂μ.toMeasure, x.val.val X = c := by
  let c := ∫ X, x.val.val X ∂μ.toMeasure
  let y := x.val - c • vacuum μ
  have hy : _root_.UniqueCFT.Radial.Mode hcf.1 0 y := by
    intro t ht
    have hx := (mem_level_iff hμ hcf).mp x.property t ht
    simp only [y,map_sub,map_smul,hx,S_vacuum hμ hcf,mul_zero,Real.exp_zero,one_smul]
  have hs : _root_.UniqueCFT.Radial.Even hμ y := by
    have hx : spin hμ x.val = x.val := congrArg Subtype.val he
    change spin hμ (x.val - c • vacuum μ) = _
    rw [map_sub,map_smul,hx,spin_vacuum]
  have hv : ⟪vacuum μ,vacuum μ⟫ = 1 := by
    rw [← mean_vacuum,integral_congr_ae (show (vacuum μ).val =ᵐ[μ.toMeasure] fun _ => (1:ℝ)
      from vacuum_ae μ)]
    simp
  have hz : (∫ X, y.val X ∂μ.toMeasure) = 0 := by
    rw [mean_vacuum]
    unfold y c
    rw [inner_sub_left,_root_.UniqueCFT.Radial.sphere_smul_left,hv,mul_one,mean_vacuum,sub_self]
  have hzero := hy.parity_gap hμ hs hz 0 (.inl rfl) (fun h => by linarith only [h])
  have hconst : x.val = c • vacuum μ := sub_eq_zero.mp hzero
  refine ⟨c,?_⟩
  rw [hconst]
  filter_upwards [Lp.coeFn_smul c (vacuum μ).val,vacuum_ae μ] with X hx hv'
  change (c • (vacuum μ).val : _root_.UniqueCFT.Radial.Ambient μ) X = c
  rw [hx,Pi.smul_apply,hv',smul_eq_mul,mul_one]

theorem section_zero_even (x : level hcf.1 0) (he : levelSpin hμ hcf 0 x = x) :
    ∃ c : ℝ, radialSection hμ hcf hL h 0 x = c • Arc.one P.menu.A := by
  obtain ⟨c,hc⟩ := zero_even_constant hμ hcf x he
  refine ⟨c,Subtype.ext (funext fun z => ?_)⟩
  rw [radialSection_apply,Projection.posterior]
  change _ = c * 1
  rw [mul_one]
  have hm (k : ℕ) : Projection.mean μ K (box k) z x.val.val = c := by
    have hi : (∫ X, x.val.val X * Lift.record K (box k) z X ∂μ.toMeasure) =
        ∫ X, c * Lift.record K (box k) z X ∂μ.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hc] with X hx
      rw [hx]
    rw [Projection.mean,hi,integral_const_mul]
    exact mul_div_cancel_right₀ _ (Projection.mass_pos hL μ (box k) z).ne'
  simp_rw [hm]
  exact tendsto_const_nhds.limUnder_eq

end UniqueCFT.Report.Null
end
