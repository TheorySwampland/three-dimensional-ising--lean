module

public import NonzeroQFT.InsertionDenseCollision
public import NonzeroQFT.InsertionPointProbe
import Mathlib.Analysis.Normed.Group.Bounded

/-! Coefficient approximation of a word in the OS Hilbert space. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

variable {μ : FieldLaw} {m : FieldMirror} {n : ℕ}

/-- The completion map commutes with the finite linear combination of words. -/
theorem coe_denseVector_eq_sum (D : Datum μ m) {ι : Type*} [Fintype ι]
    (f : ι → Fin n → Probe m) (c : ι → ℂ) :
    (denseVector D f c : Hilbert D) =
      ∑ i, c i • (word D (wordOfProbes (f i)) : Hilbert D) := by
  change (UniformSpace.Completion.toCompl : State D →+ Hilbert D)
      (∑ i, c i • word D (wordOfProbes (f i))) = _
  simp only [map_sum, UniformSpace.Completion.toCompl_apply, UniformSpace.Completion.coe_smul]

/-- Uniformly bounded coefficients with one compact support approximate a word
in OS norm if they approach its coefficient at every configuration with distinct points. -/
theorem tendsto_coe_denseVector_wordOfProbes (D : Datum μ m)
    {M : MomentDistribution} {ρ : Measure (Config 2 (n + n))}
    (hρ : RepresentsJointMeasure M (n + n) ρ) (hM : RepresentsFieldMoments μ M)
    (hnull : ρ (coincidenceLocus 2 (n + n)) = 0)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (f : (j : ℕ) → ι j → Fin n → Probe m) (c : (j : ℕ) → ι j → ℂ)
    (g : Fin n → Probe m) {C : ℝ} (hbound : ∀ j x, ‖denseCoefficient (f j) (c j) x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hfSupport : ∀ j x, x ∉ K → denseCoefficient (f j) (c j) x = 0)
    (hgSupport : ∀ x, x ∉ K → (∏ i, ((g i).val (x i) : ℂ)) = 0)
    (hpoint : ∀ x, Function.Injective x →
      Tendsto (fun j => denseCoefficient (f j) (c j) x) atTop
        (𝓝 (∏ i, ((g i).val (x i) : ℂ)))) :
    Tendsto (fun j => (denseVector D (f j) (c j) : Hilbert D)) atTop
      (𝓝 (word D (wordOfProbes g) : Hilbert D)) := by
  let G (x : Config 2 n) : ℂ := ∏ i, ((g i).val (x i) : ℂ)
  have hG : Continuous G := continuous_finsetProd _ fun i _ =>
    Complex.continuous_ofReal.comp ((g i).val.continuous.comp (continuous_apply i))
  have hGcompact : HasCompactSupport G := HasCompactSupport.intro' hK hK.isClosed hgSupport
  obtain ⟨B, hB⟩ := hGcompact.exists_bound_of_continuous hG
  let probes (j : ℕ) : Option (ι j) → Fin n → Probe m
    | none => g
    | some i => f j i
  let coeff (j : ℕ) : Option (ι j) → ℂ
    | none => -1
    | some i => c j i
  have hdiffCoeff (j : ℕ) (x : Config 2 n) :
      denseCoefficient (probes j) (coeff j) x = denseCoefficient (f j) (c j) x - G x := by
    simp only [denseCoefficient, Fintype.sum_option, probes, coeff, neg_one_mul, G,
      sub_eq_add_neg]
    exact add_comm _ _
  have hdiffVector (j : ℕ) :
      denseVector D (probes j) (coeff j) = denseVector D (f j) (c j) - word D (wordOfProbes g) := by
    simp only [denseVector, Fintype.sum_option, probes, coeff, neg_smul, one_smul, wordOfProbes,
      sub_eq_add_neg]
    exact add_comm _ _
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hbound 0 0)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlim := tendsto_denseVector_zero_of_offCoincidence D hρ hM hnull probes coeff
    (add_nonneg hC₀ hB₀)
    (fun j x => by rw [hdiffCoeff]; exact (norm_sub_le _ _).trans (add_le_add (hbound j x) (hB x)))
    hK
    (fun j x hx => by rw [hdiffCoeff, hfSupport j x hx, show G x = 0 from hgSupport x hx, sub_zero])
    (fun x hx => by
      simp only [hdiffCoeff]
      exact tendsto_sub_nhds_zero_iff.mpr (hpoint x hx))
  simp only [hdiffVector] at hlim
  have hstate : Tendsto (fun j => denseVector D (f j) (c j)) atTop
      (𝓝 (word D (wordOfProbes g))) := tendsto_sub_nhds_zero_iff.mp hlim
  exact ((UniformSpace.Completion.continuous_coe (State D)).tendsto _).comp hstate

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
