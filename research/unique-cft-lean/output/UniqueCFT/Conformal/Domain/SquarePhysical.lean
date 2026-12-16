module

public import UniqueCFT.Conformal.Domain.SquarePair
public import UniqueCFT.Conformal.Domain.SpinGeometry

/-! Separated square estimates for arbitrary local L² records of the
limiting field. First take the free-box limit on each mesh, then the
weak field limit on bounded continuous cylinders, finally use closure
in each L² record. No fourth-moment convergence is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Mixing
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set (Point 2)} {C d : ℝ} {k : ℕ}

theorem sampled_tendsto (hμ : IsSubsequentialScalingLimit ν p a μ)
    {F : TemperedField → ℝ} (hf : Continuous F) {K : ℝ} (hb : ∀ ω, ‖F ω‖ ≤ K) :
    Tendsto (fun j => ∫ σ, F (normalizedMagnetization ν p (a j) σ) ∂ν.val.toMeasure)
      atTop (𝓝 (∫ ω, F ω ∂μ.toMeasure)) := by
  let G := BoundedContinuousFunction.mkOfBound (⟨F,hf⟩ : C(TemperedField,ℝ)) (K+K)
    (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y)))
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ.2 G).congr fun j => ?_
  rw [Function.comp_apply, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  exact integral_map (Coupling.normalized_measurable ν p (hμ.1.1 j)).aemeasurable
    hf.measurable.aestronglyMeasurable

private theorem real_norm_sq (x : Lp ℝ 2 μ.toMeasure) :
    ‖x‖ ^ 2 = ∫ ω, x ω ^ 2 ∂μ.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply, sq]

private theorem square_from_sample {F G : TemperedField → ℝ}
    {f g : Lp ℝ 2 μ.toMeasure} {K L : ℝ}
    (hF : Continuous F) (hG : Continuous G) (hK : ∀ ω, |F ω| ≤ K) (hL : ∀ ω, |G ω| ≤ L)
    (hf : f =ᵐ[μ.toMeasure] F) (hg : g =ᵐ[μ.toMeasure] G)
    (h : (∫ ω, F ω ^ 2 * G ω ^ 2 ∂μ.toMeasure) ≤
      C * (∫ ω, F ω ^ 2 ∂μ.toMeasure) * ∫ ω, G ω ^ 2 ∂μ.toMeasure) : Square C f g := by
  have hi : Integrable (fun ω => F ω ^ 2 * G ω ^ 2) μ.toMeasure := by
    refine Integrable.of_bound ((hF.pow 2).mul (hG.pow 2)).aestronglyMeasurable
      (K^2 * L^2) (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hK _) _) (pow_le_pow_left₀
      (abs_nonneg _) (hL _) _) (sq_nonneg _) (sq_nonneg _)
  unfold Square
  have hu : (fun ω => f ω ^ 2) =ᵐ[μ.toMeasure] (fun ω => F ω ^ 2) :=
    hf.mono fun _ he => congrArg (· ^ 2) he
  have hv : (fun ω => g ω ^ 2) =ᵐ[μ.toMeasure] (fun ω => G ω ^ 2) :=
    hg.mono fun _ he => congrArg (· ^ 2) he
  rw [real_norm_sq, real_norm_sq, integral_congr_ae hu, integral_congr_ae hv]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hf,hg] with ω h₁ h₂
  rw [h₁,h₂]

/-- A single comparison constant works at all spacings and on all
bounded or unbounded receiving regions. -/
theorem exists_square (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw},
        IsSubsequentialScalingLimit ν p a μ →
      ∀ {U V : Set (Point 2)} {d : ℝ}, Gap k d U V →
      ∀ {f g : Lp ℝ 2 μ.toMeasure}, f ∈ lpMeas ℝ ℝ (Coupling.localField U) 2 μ.toMeasure →
        g ∈ lpMeas ℝ ℝ (Coupling.localField V) 2 μ.toMeasure → Square C f g := by
  obtain ⟨b,C,_,hC,h⟩ := exists_spin_product ν (2*k) (by positivity)
  refine ⟨C,hC,?_⟩
  intro p a μ hμ U V d hd f g hf hg
  refine square_of_cylinders ?_ hf hg
  intro x hx y hy
  obtain ⟨F,K,hF,hK,hx',hu⟩ := cylinder_sampled ν p hx
  obtain ⟨G,L,hG,hL,hy',hv⟩ := cylinder_sampled ν p hy
  apply square_from_sample hF hG hK hL hx' hy'
  have h₁ (ω : TemperedField) : ‖F ω ^ 2‖ ≤ K^2 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK ω) _
  have h₂ (ω : TemperedField) : ‖G ω ^ 2‖ ≤ L^2 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL ω) _
  have h₃ (ω : TemperedField) : ‖F ω ^ 2 * G ω ^ 2‖ ≤ K^2*L^2 := by
    rw [norm_mul]
    exact mul_le_mul (h₁ ω) (h₂ ω) (norm_nonneg _) (sq_nonneg _)
  apply le_of_tendsto_of_tendsto (sampled_tendsto hμ ((hF.pow 2).mul (hG.pow 2)) h₃)
    (((sampled_tendsto hμ (hF.pow 2) h₁).const_mul C).mul (sampled_tendsto hμ (hG.pow 2) h₂))
  filter_upwards [hd.eventually hμ.1 b] with n hn
  obtain ⟨S,hS,hf'⟩ := hu _ (hμ.1.1 n)
  obtain ⟨T,hT,hg'⟩ := hv _ (hμ.1.1 n)
  obtain ⟨o,hs,ht⟩ := hd.lattice (hμ.1.1 n) hn.2 hS hT
  exact h o _ hn.1 S T hs ht
    (fun σ => F (normalizedMagnetization ν p (a n) σ) ^ 2)
    (fun σ => G (normalizedMagnetization ν p (a n) σ) ^ 2)
    (fun σ τ he => congrArg (· ^ 2) (hf' σ τ he))
    (fun σ τ he => congrArg (· ^ 2) (hg' σ τ he))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
