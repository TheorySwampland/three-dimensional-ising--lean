module

public import NonzeroQFT.TranslationEnergy
public import NonzeroQFT.TranslationHilbert
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong continuity and adjoints of the actual real OS translations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace NNReal Topology

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

/-- A finite joint energy law supported at nonnegative energy has a continuous transform
on all nonnegative times and transverse displacements, including time zero. -/
theorem continuous_packetEnergyFourier_nnreal (ρ : FiniteMeasure (ℝ × P₂))
    (hρ : ∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) :
    Continuous fun w : ℝ≥0 × P₂ => packetEnergyFourier ρ (w.1 : ℝ) w.2 := by
  rw [continuous_iff_continuousAt]
  intro w
  apply tendsto_integral_filter_of_norm_le_const
    (F := fun u : ℝ≥0 × P₂ => packetEnergyFourierKernel (u.1 : ℝ) u.2)
  · exact Eventually.of_forall fun u => (show Continuous (packetEnergyFourierKernel (u.1 : ℝ) u.2)
      from by unfold packetEnergyFourierKernel; fun_prop).aestronglyMeasurable
  · refine ⟨1, Eventually.of_forall fun u => hρ.mono fun q hq => ?_⟩
    rw [packetEnergyFourierKernel, Complex.norm_exp, Complex.add_re, Complex.ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg u.1.property hq))
  · exact ae_of_all _ fun q =>
      (show Continuous (fun u : ℝ≥0 × P₂ => packetEnergyFourierKernel (u.1 : ℝ) u.2 q)
        from by unfold packetEnergyFourierKernel; fun_prop).continuousAt.tendsto

section Operators

variable {μ : FieldLaw} {m : FieldMirror} {v : Point 2}
variable (D : Datum μ m) (hv : PacketNormal m v) (transverse : P₂ →L[ℝ] Point 2)
  (hy : ∀ y, m.reflect (transverse y) = transverse y)
  (contract : ∀ (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ),
    ‖polynomial D (action (translationWord hv transverse hy t y) P)‖ ≤ ‖polynomial D P‖)

local notation "T" => translationHilbert D hv transverse hy contract

/-- Reflection and stationarity give the translation identity on the entire completion. -/
theorem inner_translationHilbert_pair (s : ℝ≥0) (x : P₂) (t : ℝ≥0) (y : P₂)
    (z w : Hilbert D) :
    ⟪T s x z, T t y w⟫_ℂ = ⟪z, T (s + t) (y - x) w⟫_ℂ := by
  refine (denseRange_polynomial D).induction_on z
    (isClosed_eq ((T s x).continuous.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro P
  refine (denseRange_polynomial D).induction_on w
    (isClosed_eq (continuous_const.inner (T t y).continuous)
      (continuous_const.inner (T (s + t) (y - x)).continuous)) ?_
  intro Q
  exact inner_translationHilbert_polynomial_pair D hv transverse hy contract s x t y P Q

/-- Taking an adjoint reverses the tangential displacement and preserves the normal time. -/
theorem adjoint_translationHilbert (t : ℝ≥0) (y : P₂) : (T t y).adjoint = T t (-y) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_
  simpa using inner_translationHilbert_pair D hv transverse hy contract t (-y) 0 0 z w

/-- Time-zero translations act unitarily in the transverse plane. -/
theorem translationHilbert_transverse_unitary (y : P₂) : T 0 y ∈ unitary (Hilbert D →L[ℂ] Hilbert D) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_translationHilbert]
  simp only [ContinuousLinearMap.mul_def, ← translationHilbert_add,
    zero_add, neg_add_cancel, add_neg_cancel, translationHilbert_zero, ContinuousLinearMap.one_def,
    and_self]

/-- Normal translations are self-adjoint. -/
theorem translationHilbert_normal_selfAdjoint (t : ℝ≥0) : IsSelfAdjoint (T t 0) := by
  change (T t 0).adjoint = T t 0
  simpa using adjoint_translationHilbert D hv transverse hy contract t (0 : P₂)

/-- Normal translations are positive operators, since each is the square of the self-adjoint
translation at half its time. -/
theorem translationHilbert_normal_positive (t : ℝ≥0) : (T t 0).IsPositive := by
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self (T (t / 2) 0)
  simpa only [adjoint_translationHilbert, neg_zero, ← translationHilbert_add, add_halves, add_zero]
    using h

private theorem continuous_translationHilbert_vector_of_diagonal (z : Hilbert D)
    (hdiag : Continuous fun u : ℝ≥0 × P₂ => ⟪z, T u.1 u.2 z⟫_ℂ) :
    Continuous fun u : ℝ≥0 × P₂ => T u.1 u.2 z := by
  rw [continuous_iff_continuousAt]
  intro w
  let F (u : ℝ≥0 × P₂) := ⟪z, T u.1 u.2 z⟫_ℂ
  let Φ (u : ℝ≥0 × P₂) : ℝ :=
    (F (u.1 + u.1, 0)).re - 2 * (F (u.1 + w.1, w.2 - u.2)).re + (F (w.1 + w.1, 0)).re
  have hF : Continuous F := hdiag
  have hΦ : Continuous Φ := by dsimp only [Φ]; fun_prop
  have heq (u : ℝ≥0 × P₂) : dist (T u.1 u.2 z) (T w.1 w.2 z) ^ 2 = Φ u := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [inner_translationHilbert_pair, sub_self, F, Φ]
    rfl
  have hzero : Φ w = 0 := by rw [← heq, dist_self, zero_pow (by decide)]
  change Tendsto _ (𝓝 w) (𝓝 (T w.1 w.2 z))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ u in 𝓝 w, Φ u < ε ^ 2 := by
    have hlim : Tendsto Φ (𝓝 w) (𝓝 0) := hzero ▸ hΦ.continuousAt.tendsto
    exact hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  exact hsmall.mono fun u hu => (sq_lt_sq₀ dist_nonneg hε.le).mp ((heq u).trans_lt hu)

/-- Continuous diagonal matrix elements on finite polynomials imply strong continuity of
the contraction translations on all Hilbert vectors. -/
theorem continuous_translationHilbert_of_diagonal
    (hdiag : ∀ P : Word m →₀ ℂ, Continuous fun u : ℝ≥0 × P₂ =>
      ⟪(polynomial D P : Hilbert D), T u.1 u.2 (polynomial D P : Hilbert D)⟫_ℂ)
    (z : Hilbert D) : Continuous fun u : ℝ≥0 × P₂ => T u.1 u.2 z := by
  rw [continuous_iff_continuousAt]
  intro w
  change Tendsto _ (𝓝 w) (𝓝 (T w.1 w.2 z))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨P, hP⟩ := (denseRange_polynomial D).exists_dist_lt z hε₃
  let p : Hilbert D := polynomial D P
  have hc := continuous_translationHilbert_vector_of_diagonal D hv transverse hy contract p (hdiag P)
  have hdist (u : ℝ≥0 × P₂) : dist (T u.1 u.2 z) (T u.1 u.2 p) ≤ dist z p := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_translationHilbert_apply_le D hv transverse hy contract u.1 u.2 (z - p)
  have hlocal : ∀ᶠ u : ℝ≥0 × P₂ in 𝓝 w, dist (T u.1 u.2 p) (T w.1 w.2 p) < ε / 3 :=
    Metric.tendsto_nhds.mp hc.continuousAt.tendsto _ hε₃
  filter_upwards [hlocal] with u hu
  calc
    dist (T u.1 u.2 z) (T w.1 w.2 z) ≤ dist (T u.1 u.2 z) (T u.1 u.2 p) +
        dist (T u.1 u.2 p) (T w.1 w.2 p) + dist (T w.1 w.2 p) (T w.1 w.2 z) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (T w.1 w.2 p)]
      linarith [hdist u, hdist w, (show dist z p < ε / 3 from hP)]

end Operators

variable {μ : FieldLaw} {m : FieldMirror}

/-- The real normal and transverse translations of an actual Ising tangent are jointly
strongly continuous on the nonnegative-time half-space. -/
theorem continuous_translationHilbert_of_tangent (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (transverse : P₂ →L[ℝ] Point 2) (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (D : Datum μ m) (z : Hilbert D) :
    Continuous fun u : ℝ≥0 × P₂ => translationHilbert D hv transverse hy
      (norm_polynomial_translation_le ν p ha hw hm m hv transverse hy D) u.1 u.2 z := by
  apply continuous_translationHilbert_of_diagonal
  intro P
  obtain ⟨ρ, hρ, hP⟩ := exists_polynomial_translation_energy_measure ν p ha hw hm m hv transverse hy P
  simp_rw [inner_translationHilbert_polynomial, hP]
  exact continuous_packetEnergyFourier_nnreal ρ hρ

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
