module

public import UniqueCFT.Conformal.Magnetic.TraceSeparated
public import UniqueCFT.Field.Coupling.ShiftLp
public import UniqueCFT.Field.GNS.Translation

/-! A separated sharp-time pairing is an integral of the actual radial
profile against the two spatial tests. Both sites may move in space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {w : Point 2} {u v : trials}

theorem shiftLp_vector (hμ : IsSubsequentialScalingLimit ν q a μ) (w : Point 2) (f : RealTest) :
    shiftLp hμ w (vector hμ f) = vector hμ (GNS.shift w f) := by
  apply Lp.ext
  have hw := shift_preserving hμ w
  exact ((Lp.coeFn_compMeasurePreserving (vector hμ f) hw).trans
    (hw.quasiMeasurePreserving.ae_eq_comp (vector_ae hμ f))).trans
      (vector_ae hμ (GNS.shift w f)).symm

theorem vector_shifted (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (w : Point 2) {f g : RealTest}
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ⟪vector hμ f, shiftLp hμ w (vector hμ g)⟫_ℝ =
      ∫ z : Point 2 × Point 2, f z.1 * g z.2 * radial K (radius (z.2+w-z.1)) := by
  have hg' : HasCompactSupport ⇑(GNS.shift w g) := hg.comp_homeomorph (Homeomorph.subRight w)
  rw [shiftLp_vector, vector_inner_radial hμ hK hf hg']
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2 × Point 2)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  conv_lhs => rw [← integral_add_right_eq_self _ ((0,w) : Point 2 × Point 2)]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, GNS.shift_apply, add_sub_cancel_right]

namespace Profile

variable (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K)

include hK in
theorem separated_eq (u v : trials) (n : ℕ)
    (hn : HeatField.scale n ≤ w 0 / 2) :
    ⟪vector hμ (P.test u n), shiftLp hμ w (vector hμ (P.test v n))⟫_ℝ =
      ∫ x, P.separatedTerm K w u v (n,n) x := by
  rw [vector_shifted hμ hK w (P.test_compact u n) (P.test_compact v n),
    ← assemble_volume.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [assemble_apply, P.test_join, separatedTerm, weight, spatialWeight]
  by_cases ht : P.ρ n x.2.1 = 0
  · simp [ht]
  by_cases hs : P.ρ n x.2.2 = 0
  · simp [hs]
  have h₁ := P.support n (subset_tsupport _ (Function.mem_support.mpr ht))
  have h₂ := P.support n (subset_tsupport _ (Function.mem_support.mpr hs))
  rw [separatedKernel_apply K w x.1 (t := x.2) (h₁.2.le.trans hn) h₂.1.le]
  ring

include hK in
theorem limit_shifted (hw : 0 < w 0) (u v : trials) :
    ⟪P.limit hμ u, shiftLp hμ w (P.limit hμ v)⟫_ℝ =
      ∫ z, spatialWeight u v z * separatedKernel K w z 0 := by
  have ht := (P.separated_limit hμ hK hw u v).comp tendsto_atTop_diagonal
  have hu := P.converges_radial hμ hK u
  have hv := ((shiftLp hμ w).continuous.tendsto _).comp (P.converges_radial hμ hK v)
  refine tendsto_nhds_unique_of_eventuallyEq (hu.inner (𝕜 := ℝ) hv) ht ?_
  filter_upwards [HeatField.scale_tendsto.eventually_le_const (half_pos hw)] with n hn
  exact P.separated_eq hμ hK u v n hn

end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
