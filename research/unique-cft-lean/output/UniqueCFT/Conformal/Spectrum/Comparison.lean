module

public import UniqueCFT.Conformal.Spectrum.Adjoint
public import UniqueCFT.Conformal.Spectrum.Direction

/-! The mixed quadratic form of two commuting future Hamiltonians is
nonnegative. Pass to the unbounded generators through commuting bounded
positive heat differences, on the intersection of the two domains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Complex Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace ComplexOrder Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem positive_pair_bound (A B : E →L[ℂ] E) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : Commute A B) (x : E) : ‖A x - B x‖ ≤ ‖A x + B x‖ := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Commute.mul_nonneg ha hb hc)).re_inner_nonneg_right x
  have hs := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).isSymmetric
  change 0 ≤ RCLike.re ⟪x, A (B x)⟫_ℂ at hp
  have he : ⟪A x,B x⟫_ℂ = ⟪x,A (B x)⟫_ℂ := hs x (B x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), he]
  linarith

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)
    {a b : Point d} (ha : a ∈ closedFutureCone d) (hb : b ∈ closedFutureCone d)

def heatDifference (t : ℝ) : space R →L[ℂ] space R :=
  1 - (axis R a ha).act (vertical t)

theorem heatDifference_apply (t : ℝ) (x : space R) :
    heatDifference R ha t x = x - (heat R a ha).T t x := rfl

theorem heatDifference_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heatDifference R ha t :=
  sub_nonneg.mpr (vertical_le_one (positiveSpectrum R a ha) ht)

theorem heatDifference_commute {t : ℝ} (ht : 0 ≤ t) :
    Commute (heatDifference R ha t) (heatDifference R hb t) := by
  have hv : 0 ≤ (vertical t).im := by simpa using ht
  change heatDifference R ha t * heatDifference R hb t =
    heatDifference R hb t * heatDifference R ha t
  ext x
  change heatDifference R ha t (heatDifference R hb t x) =
    heatDifference R hb t (heatDifference R ha t x)
  simp only [heatDifference, sub_apply, one_apply_eq_self, map_sub]
  rw [axis_commute R a b ha hb hv hv]
  abel

theorem heatDifference_tendsto {x : space R} (hx : x ∈ (timeGroup R a).generatorDomain) :
    Tendsto (fun t : ℝ => t⁻¹ • heatDifference R ha t x) (𝓝[>] 0)
      (𝓝 (energy (timeGroup R a) x)) := by
  have hd := (heat R a ha).derivative x hx 0 (mem_Ici.mpr le_rfl)
  rw [(heat R a ha).zero, hasDerivWithinAt_iff_tendsto_slope] at hd
  have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp
  rw [hs] at hd
  simpa only [slope_def_module, sub_zero, (heat R a ha).zero, neg_neg,
    ← smul_neg, neg_sub, heatDifference_apply] using hd.neg

include ha hb in
theorem norm_energy_difference_le {x : space R}
    (hxa : x ∈ (timeGroup R a).generatorDomain)
    (hxb : x ∈ (timeGroup R b).generatorDomain) :
    ‖energy (timeGroup R a) x - energy (timeGroup R b) x‖ ≤
      ‖energy (timeGroup R a) x + energy (timeGroup R b) x‖ := by
  have h₁ := heatDifference_tendsto R ha hxa
  have h₂ := heatDifference_tendsto R hb hxb
  refine le_of_tendsto_of_tendsto (h₁.sub h₂).norm (h₁.add h₂).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [← smul_sub, ← smul_add, norm_smul]
  exact mul_le_mul_of_nonneg_left (positive_pair_bound _ _
    (heatDifference_nonneg R ha ht.le) (heatDifference_nonneg R hb ht.le)
    (heatDifference_commute R ha hb ht.le) x) (norm_nonneg _)

end UniqueCFT.GNS.Spectrum
end
