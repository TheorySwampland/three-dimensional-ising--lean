module

public import UniqueCFT.Conformal.Spectrum.Tube
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Adjoint reflection of the vacuum evolution. Imaginary-time operators
are positive contractions and tend strongly to the identity at the edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Complex Diamond.Domain Filter Set
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U)

private theorem reflected {F : ℂ → ℂ} {A : ℝ} (hF : UpperBound F A) :
    UpperBound (fun z => conj (F (-conj z))) A := by
  constructor
  · intro z hz
    have hn : -conj z ∈ {w : ℂ | 0 < w.im} := by
      simpa only [mem_ofPred_eq, neg_im, conj_im, neg_neg] using hz
    have hd := hF.hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hn)
    have hd' : DifferentiableAt ℂ (fun w => F (-w)) (conj z) :=
      hd.comp (conj z) differentiableAt_id.neg
    simpa only [Function.comp_def, conj_conj] using hd'.conj_conj.differentiableWithinAt
      (s := {w : ℂ | 0 < w.im})
  · exact continuous_star.comp_continuousOn
      (hF.cont.comp (continuous_star.neg.continuousOn)
        (fun z hz => by simpa only [mem_ofPred_eq, neg_im, star_def, conj_im, neg_neg] using hz))
  · intro z hz
    rw [norm_conj]
    exact hF.bound _ (by simpa using hz)

private theorem upper_inner (x y : E) :
    UpperBound (fun z => ⟪x, continuation hU z y⟫_ℂ) (‖x‖ * ‖y‖) where
  hol := (innerSL ℂ x).differentiable.comp_differentiableOn (upper hU y).hol
  cont := (innerSL ℂ x).continuous.comp_continuousOn (upper hU y).cont
  bound z _ := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (continuation_contract hU z y) (norm_nonneg _))

theorem continuation_inner {z : ℂ} (hz : 0 ≤ z.im) (x y : E) :
    ⟪x, continuation hU z y⟫_ℂ = ⟪continuation hU (-conj z) x, y⟫_ℂ := by
  have he (t : ℝ) : ⟪x, continuation hU t y⟫_ℂ =
      conj ⟪y, continuation hU (-conj (t : ℂ)) x⟫_ℂ := by
    rw [conj_ofReal, ← ofReal_neg, continuation_real, continuation_real, inner_conj_symm]
    conv_rhs => rw [← inner_group U t]
    rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self]
  exact ((upper_inner hU x y).unique (reflected (upper_inner hU y x)) he hz).trans
    (inner_conj_symm ..)

theorem continuation_adjoint {z : ℂ} (hz : 0 ≤ z.im) :
    (continuation hU z).adjoint = continuation hU (-conj z) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, continuation_inner hU hz]

theorem vertical_selfAdjoint {s : ℝ} (hs : 0 ≤ s) :
    (continuation hU (vertical s)).adjoint = continuation hU (vertical s) := by
  rw [continuation_adjoint hU (by simpa using hs : 0 ≤ (vertical s).im)]
  simp [vertical]

theorem vertical_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ continuation hU (vertical s) := by
  have hh : 0 ≤ (vertical (s/2)).im := by simpa using div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2)
  have he : continuation hU (vertical s) = (continuation hU (vertical (s/2))).adjoint.comp
      (continuation hU (vertical (s/2))) := by
    rw [vertical_selfAdjoint hU (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2))]
    ext x
    rw [ContinuousLinearMap.comp_apply, ← continuation_add hU hh hh,
      show vertical (s/2) + vertical (s/2) = vertical s by
        rw [vertical, vertical, ← add_mul, ← ofReal_add, add_halves]]
  rw [he]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _)

theorem vertical_le_one {s : ℝ} (hs : 0 ≤ s) : continuation hU (vertical s) ≤ 1 := by
  have hb : ‖continuation hU (vertical s)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => (continuation_contract hU _ x).trans_eq (one_mul _).symm)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (vertical_nonneg hU hs)).mp hb

theorem groupHeat_tendsto (x : E) :
    Tendsto (fun u => (groupHeat hU).T u x) (𝓝[>] 0) (𝓝 x) := by
  have ht : ContinuousWithinAt (fun s => continuation hU (vertical s) x) (Ioi 0) 0 :=
    (vertical_cont hU x 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have he : continuation hU (vertical 0) x = x := (groupHeat hU).zero x
  have hh := ht.tendsto
  rw [he] at hh
  exact hh

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom

theorem heat_tendsto {d : ℕ} [NeZero d] (R : WightmanFamily d) (e : Point d)
    (he : e ∈ closedFutureCone d) (x : space R) :
    Tendsto (fun u => (heat R e he).T u x) (𝓝[>] 0) (𝓝 x) :=
  groupHeat_tendsto (positiveSpectrum R e he) x

end UniqueCFT.GNS.Spectrum
end
