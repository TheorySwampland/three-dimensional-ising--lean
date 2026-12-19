module

public import StressTensor.IsingIII.EvenPair.Window.Single

/-! At positive heat time a fixed magnetic leg may be moved to the
testing vector. This gives two separate one-window estimates and an
error controlled by the product of the two ordinary L¹ norms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Window

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace
open StressTensor.IsingIII.EvenPair.Point (window single pair pair_first pair_second)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

#check @PlanePair.heat_pair
#check @Plane.Product.symmetric
#check @heat_inner
#check @Entropy.Planar.eq_of_ae
#check @integral_inner
#check @le_of_tendsto
#check @Filter.eventually_atTop

theorem pair_swap (u v : Plane.trials) : pair M hμ F u v = pair M hμ F v u := by
  apply (M.identification hμ).injective
  apply Entropy.Planar.eq_of_ae
  filter_upwards [pair_second M hμ F u v, pair_second M hμ F v u, pair_first M hμ F u,
    pair_first M hμ F v] with ω huv hvu hu hv
  rw [huv, hvu, hu, hv, smul_comm]

theorem heat_pair_partial {d : ℝ} (hd : 0 < d) (z : GNS.space R) (u : Plane.trials) :
    ∃ y : GNS.space R, ∀ v : Plane.trials,
      ⟪z, (timeHeat R).T d (pair M hμ F u v)⟫_ℂ = ⟪y, single M hμ F v⟫_ℂ := by
  obtain ⟨y, _, hy, _⟩ := PlanePair.heat_pair M hμ F u u hd z
  refine ⟨y, fun v => ?_⟩
  have ht : ⟪(timeHeat R).T d z, pair M hμ F u v⟫_ℂ =
      ⟪z, (timeHeat R).T d (pair M hμ F u v)⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hd.le _ _
  have he := hy.symmetric (pair_second M hμ F u v)
  rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map] at he
  exact ht.symm.trans he.symm

theorem single_estimate (z : GNS.space R) (u : Plane.trials) {C : ℝ}
    (h : ∀ᶠ n in atTop, ∀ X ∈ tsupport u.val, ‖⟪z, single M hμ F (window X n)⟫_ℂ‖ ≤ C) :
    ‖⟪z, single M hμ F u⟫_ℂ‖ ≤ (∫ X, ‖u.val X‖) * C := by
  refine le_of_tendsto ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ)
    (single_average M hμ F u)).norm ?_
  filter_upwards [h] with n hn
  rw [spatialAverage_apply, ← integral_inner (Plane.integrable_spatial_orbit R u _)]
  refine (norm_integral_le_of_norm_le ((Plane.trial_integrable u).norm.mul_const C) ?_).trans_eq
    (integral_mul_const _ _)
  refine .of_forall fun X => ?_
  rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real]
  by_cases hx : u.val X = 0
  · simp [hx]
  have he := hn X (subset_tsupport _ (Function.mem_support.mpr hx))
  rw [← single_move M hμ F X (Plane.pointTrial n)]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem pair_estimate {d : ℝ} (hd : 0 < d) (z : GNS.space R) (u v : Plane.trials) {C : ℝ}
    (h : ∀ᶠ k : ℕ × ℕ in atTop, ∀ X ∈ tsupport u.val, ∀ Y ∈ tsupport v.val,
      ‖⟪z, (timeHeat R).T d (pair M hμ F (window X k.1) (window Y k.2))⟫_ℂ‖ ≤ C) :
    ‖⟪z, (timeHeat R).T d (pair M hμ F u v)⟫_ℂ‖ ≤
      (∫ Y, ‖v.val Y‖) * ((∫ X, ‖u.val X‖) * C) := by
  obtain ⟨⟨i,j⟩, hij⟩ := eventually_atTop.mp h
  obtain ⟨ξ,hξ⟩ := heat_pair_partial M hμ F hd z u
  rw [hξ]
  apply single_estimate M hμ F ξ v
  filter_upwards [eventually_ge_atTop j] with m hm
  intro Y hY
  rw [← hξ, pair_swap M hμ F u]
  obtain ⟨η,hη⟩ := heat_pair_partial M hμ F hd z (window Y m)
  rw [hη]
  apply single_estimate M hμ F η u
  filter_upwards [eventually_ge_atTop i] with n hn
  intro X hX
  rw [← hη, pair_swap M hμ F (window Y m)]
  exact hij (n,m) ⟨hn,hm⟩ X hX Y hY

#check @pair_swap
#print axioms pair_swap
#check @heat_pair_partial
#print axioms heat_pair_partial
#check @single_estimate
#print axioms single_estimate
#check @pair_estimate
#print axioms pair_estimate

end StressTensor.IsingIII.EvenPair.Window
end
