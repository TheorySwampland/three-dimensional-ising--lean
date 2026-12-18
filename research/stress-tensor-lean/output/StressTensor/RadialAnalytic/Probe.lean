module

public import StressTensor.Shear.Matrix.Spin
import UniqueCFT.Conformal.DistributionMoment
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! A fixed exterior magnetic window detects the unit magnetic state.
Only the strictly positive coefficient of the separated magnetic
two-point function and the shrinking-window limit are used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open Joint Fusion
open UniqueCFT (wardProduct tsupport_wardProduct hasCompactSupport_wardProduct
  contDiff_wardProduct integral_wardProduct)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {hm : Lower.Magnetic μ Δ} {V : Point 2 → ℝ → Ambient μ}

theorem probe_local {g : RealTest} (hm : Lower.Magnetic μ Δ) {U : Set (Point 2)}
    (hg : HasCompactSupport (g : Point 2 → ℝ)) (hu : tsupport (g : Point 2 → ℝ) ⊆ U) :
    probe hm g ∈ localSpace μ U :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((measurable_eval hg hu).stronglyMeasurable.aestronglyMeasurable.congr (probe_ae hm g).symm)

theorem probe_inner (hm : Lower.Magnetic μ Δ) (f g : RealTest) :
    ⟪probe hm f,probe hm g⟫ = mixedMoment μ ![f,g] := by
  rw [L2.inner_def,mixedMoment]
  apply integral_congr_ae
  filter_upwards [probe_ae hm f,probe_ae hm g] with ω h₁ h₂
  simp only [Real.inner_apply,h₁,h₂,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem bump_lower {K : CorrelationKernel}
    (hK : RepresentsSeparatedMoments μ K) {f : Fin 2 → RealTest} {x : Lower.Position}
    {B : ℝ} (hδ : 0 < δ) (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ)
    (hb : ∀ z ∈ Metric.closedBall x δ, z 0 0 < z 1 0 ∧ B < K 2 z) :
    B ≤ mixedMoment μ f := by
  have hc := hasCompactSupport_wardProduct (f := f) fun i => (hf i).hasCompactSupport
  have hs : tsupport (wardProduct f) ⊆ Metric.closedBall x δ := by
    intro z hz
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff hδ.le).mpr
    exact fun i => Metric.mem_closedBall.mp ((closure_minimal (hf i).support
      Metric.isClosed_closedBall) (tsupport_wardProduct f hz i))
  obtain ⟨hi,he⟩ := integral_wardProduct hK hc fun z hz =>
    Lower.ordered_injective (hb z (hs hz)).1
  have hu : (∫ z, B * wardProduct f z) = B := by
    unfold wardProduct
    rw [integral_const_mul,integral_fintype_prod_volume_eq_prod]
    simp only [fun i => (hf i).mass,Finset.prod_const_one,mul_one]
  refine (le_of_eq hu.symm).trans ?_
  rw [← he]
  refine integral_mono (((contDiff_wardProduct _).continuous.integrable_of_hasCompactSupport hc).const_mul B)
    hi ?_
  intro z
  by_cases hz : z ∈ tsupport (wardProduct f)
  · exact mul_le_mul_of_nonneg_right (hb z (hs hz)).2.le
      (Finset.prod_nonneg fun i _ => (hf i).nonneg _)
  simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero,le_refl]

include hμ hcf in
theorem MagneticProbes.unit_ne_zero (hp : MagneticProbes hm V τ) : unit V τ ≠ 0 := by
  obtain ⟨K,b,hK,hk,hb⟩ := hm.power
  let z : Point 2 := (2:ℝ) • axis 0
  let x : Lower.Position := ![0,z]
  have hx : x 0 0 < x 1 0 := by norm_num [x,z,axis,Pi.single_apply]
  have hsep : ∀ᶠ y : Lower.Position in 𝓝 x, y 0 0 < y 1 0 :=
    ((continuous_apply 0).comp (continuous_apply (0 : Fin 2))).continuousAt.eventually_lt
      ((continuous_apply 0).comp (continuous_apply (1 : Fin 2))).continuousAt hx
  have hkx : 0 < K 2 x := by
    have hn : (0:Point 2) ≠ z := fun he => hx.ne (congrFun he 0)
    rw [show x = ![(0:Point 2),z] from rfl,hk _ _ hn]
    exact mul_pos (Real.rpow_pos_of_pos (UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hn)) _) hb
  have hnear := (hk.smooth hx).continuousAt.eventually_const_lt (half_lt_self hkx)
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hsep.and hnear)
  have ho : outside 1 ∈ 𝓝 z := by
    have hr : Continuous radius := by unfold radius; fun_prop
    exact hr.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
      (show 1 < radius z by unfold z; rw [radius_scale (by norm_num),radius_axis]; norm_num))
  obtain ⟨ρ,hρ,hout⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  have hg := isUnitBumpAt_unitBumpTest z (min δ ρ) (lt_min hδ hρ)
  let g := unitBumpTest z (min δ ρ) (lt_min hδ hρ)
  have hG := probe_local hm (g := g) hg.hasCompactSupport
    ((closure_minimal hg.support Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hout))
  obtain ⟨f,hf⟩ := exists_pinches 0
  have hb' : K 2 x/2 ≤ ⟪(unit V τ).val,probe hm g⟫ := by
    apply ge_of_tendsto (hp.unit_limit hμ hcf hf hG)
    filter_upwards [hf δ hδ] with n hn
    rw [probe_inner]
    apply bump_lower hK (x := x) hδ _ (fun y hy => hd hy)
    intro i
    fin_cases i
    · exact hn
    · exact hg.mono (min_le_left _ _)
  intro h
  rw [h,Submodule.coe_zero,inner_zero_left] at hb'
  exact (half_pos hkx).not_ge hb'

end StressTensor.Shear.Element
end
