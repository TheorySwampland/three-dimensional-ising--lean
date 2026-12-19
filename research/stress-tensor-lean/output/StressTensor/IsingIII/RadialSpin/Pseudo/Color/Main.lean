module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Color.Detection
public import StressTensor.Color.Realization
import StressTensor.Detect.Fold
import Mathlib.Tactic.Ring

/-! A separated matrix cannot vanish between two nonzero third-level states
of the same two-mirror character. The expansion uses disjoint annular
probes and their individual reflected branches. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open UniqueCFT.Sampling (configurationVolume)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.Separation StressTensor.Shear
open Real (exp)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y u : Space μ} {n : ℕ} {f : Fin n → RealTest}

private theorem expand_word (hy : Third hμ hcf y) (t : ℝ) (x : Space μ)
    (c : Fin n → Fin 4) (f : Fin n → RealTest) :
    sandwich hcf.1 t x y (word c f) =
      ∑ σ : Fin n → Fin 4, Color.factor c σ *
        sandwich hcf.1 t x y (fun ω => ∏ i, ω (image (σ i) (f i))) := by
  let X := move hcf.1 t x.val
  have hw (ω : TemperedField) :
      X ω * (word c f ω * y.val ω) = ∑ σ : Fin n → Fin 4, Color.factor c σ *
        (X ω * ((∏ i, ω (image (σ i) (f i))) * y.val ω)) := by
    rw [Color.word_expansion, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  unfold sandwich
  change (∫ ω, X ω * (word c f ω * y.val ω) ∂μ.toMeasure) = _
  simp_rw [hw]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, X]
  · intro σ _
    exact ((Lp.memLp X).integrable_mul (third_product hy
      (UniqueCFT.field_product_memLp hμ (fun i => image (σ i) (f i))))).const_mul _

private theorem branch_integral (hx : Third hμ hcf x) (hy : Third hμ hcf y)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u)) (ht : 0 ≤ t)
    (hf : ∀ i, Probe (f i)) (hΩ : ∀ i, tsupport ⇑(f i) ⊆ outside (exp (-t)) ∩ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (σ : Fin n → Fin 4) :
    Integrable (Color.branch (Element.matrix hμ hcf.1 x y u) f σ) (configurationVolume 1 n) ∧
      sandwich hcf.1 t x y (fun ω => ∏ i, ω (image (σ i) (f i))) =
        exp (-3*t) * ∫ z, Color.branch (Element.matrix hμ hcf.1 x y u) f σ z
          ∂configurationVolume 1 n := by
  have hΩ' (i) : tsupport ⇑(image (σ i) (f i)) ⊆ outside (exp (-t)) ∩ inside 1 := by
    intro z hz
    have hh := hΩ i (image_tsupport (σ i) (f i) hz)
    change act (σ i) z ∈ outside (exp (-t)) ∩ inside 1 at hh
    simpa only [Set.mem_inter_iff, outside, inside, Set.mem_ofPred_eq, act_radius] using hh
  obtain ⟨hi, he⟩ := Color.sandwich_integral hμ hcf hx.2 hy.2 hu hb ht
    (fun i => image_compact (σ i) (hf i).compact) hΩ' (Color.selected_disjoint hf hd σ)
  obtain ⟨hj, he'⟩ := Color.reflected_branch (Element.matrix hμ hcf.1 x y u) f σ hi
  obtain ⟨hk, he''⟩ := Color.confine_branch _ σ (fun i => (hΩ i).trans Set.inter_subset_right) hj
  exact ⟨hk, by rw [he, he', he'']⟩

/-- Fourier cancellation of all separated pairs kills the detecting word.
Only the two original mirror signs and spin parity enter detection. -/
theorem zero_of_matrix (hx : Third hμ hcf x) (hy : Third hμ hcf y)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u))
    (h : Separation.separated (Element.matrix hμ hcf.1 x y u)) :
    x = 0 ∨ y = 0 := by
  by_cases nx : x = 0
  · exact .inl nx
  right
  by_contra ny
  obtain ⟨t, ht, n, c, f, hc, hf, hΩ, hd, hn⟩ := nonzero_annulus hx hy nx ny
  have hi := branch_integral hx hy hu hb ht.le hf hΩ hd
  have hz := Color.integrated_zero (Element.symmetric hμ hcf.1 x y u) h hc hf hd
    (fun σ => (hi σ).1)
  apply hn
  rw [expand_word hy]
  refine Eq.trans ?_ (show exp (-3*t) * _ = 0 from mul_eq_zero_of_right _ hz)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [(hi σ).2, mul_left_comm]

end StressTensor.IsingIII.RadialSpin.Pseudo
end
