module

public import UniqueCFT.Conformal.Magnetic.LawGerm
public import UniqueCFT.Conformal.Tube.Ordered
import UniqueCFT.Conformal.Tube.RealBoundary
import IsingI.Moments
import UniqueCFT.Field.Analytic

/-! A comparison on real compact Wightman words identifies arbitrary
subsequential Euclidean laws. Only positive even lengths are required.
The change of field units is forced by the normalization of the probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν ν' : CriticalState} {p p' : NormalizationTest} {a a' : ℕ → ℝ}
    {μ μ' : FieldLaw} {K K' : CorrelationKernel} {c : ℝ} {n : ℕ}
    {R R' : WightmanFamily 2}

/-- Comparison on word tensors at one length. The pairing with a joint
test is specified only through its values as an elementary tensor. -/
def WordRatio (R R' : WightmanFamily 2) (c : ℝ) (n : ℕ) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ u : Test 2 n, (∀ x, u x = ∏ i, (f i (x i) : ℂ)) →
      R.W n u = (c:ℂ)^n * R'.W n u

theorem WordRatio.ordered (h : WordRatio R R' c n)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hR' : IsWightmanReconstruction μ' R') (hK' : RepresentsSeparatedMoments μ' K')
    {x : Config 2 n} (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    K n x = c^n * K' n x := by
  obtain ⟨_,_,hE,hW,_⟩ := hR
  obtain ⟨_,_,hE',hW',_⟩ := hR'
  obtain ⟨F,hF,hb,hs⟩ := hW n
  obtain ⟨G,hG,hb',hs'⟩ := hW' n
  have h₁ : Tube.Boundary F (R.W n) := ⟨hF,fun f _ => hb f⟩
  have h₂ : Tube.Boundary G (R'.W n) := ⟨hG,fun f _ => hb' f⟩
  have h₃ := h₁.add (h₂.const_mul (-((c:ℂ)^n)))
  have hz := Tube.zero_of_real_tensors h₃.holo
  have ht : ∀ z ∈ forwardTube 2 n, F z + -((c:ℂ)^n) * G z = 0 := by
    apply hz
    intro f hf η hη
    let g (i : Fin n) : SchwartzMap (Point 2) ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM (f i)
    have hg (i) : HasCompactSupport (g i : Point 2 → ℂ) :=
      (hf i).comp_left (g := Complex.ofReal) Complex.ofReal_zero
    obtain ⟨u,hu,hc⟩ := IsingI.exists_compact_tensor g hg
    have hu' : ∀ y, u y = ∏ i, (f i (y i) : ℂ) := hu
    have he := h₃.limit u hc η hη
    simpa only [hu',h f hf u hu',neg_mul,add_neg_cancel] using he
  apply Complex.ofReal_injective
  have hf : F (wickRotate x) = (K n x : ℂ) := Tube.wick_eq_on_ordered hE hK hF hs hx
  have hg : G (wickRotate x) = (K' n x : ℂ) := Tube.wick_eq_on_ordered hE' hK' hG hs' hx
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← hf,← hg]
  have he := ht _ (IsingI.wickRotate_mem_forwardTube hx)
  rw [neg_mul,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem law_rescale_of_words (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (hμ' : IsSubsequentialScalingLimit ν' p' a' μ')
    (hR' : IsWightmanReconstruction μ' R')
    (h : ∀ n : ℕ, 0 < n → Even n → WordRatio R R' c n) :
    μ = μ'.map (fun ω : TemperedField => c • ω) := by
  obtain ⟨K,hK,_⟩ := exists_analytic_kernel hμ
  obtain ⟨K',hK',_⟩ := exists_analytic_kernel hμ'
  apply law_rescale_of_germ hμ hK hμ' hK'
  intro n hn he
  obtain ⟨x,hx⟩ := Tube.ordered_nonempty n
  exact ⟨x,Tube.ordered_injective hx,((Tube.ordered_open n).eventually_mem hx).mono
    fun _ hy => (h n hn he).ordered hR hK hR' hK' hy⟩

/-- A common variance convention removes the scalar ambiguity, even if
the scalar itself has not been assumed positive. -/
theorem law_eq_of_words (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (hμ' : IsSubsequentialScalingLimit ν' p a' μ')
    (hR' : IsWightmanReconstruction μ' R')
    (h : ∀ n : ℕ, 0 < n → Even n → WordRatio R R' c n) :
    μ = μ' := by
  have hu := law_rescale_of_words hμ hR hμ' hR' h
  have hm := congrArg (fun ρ : FieldLaw => mixedMoment ρ (fun _ : Fin 2 => p.test)) hu
  have hv := (IsingI.mixed_moments_converge ν p a μ hμ).2
  have hv' := (IsingI.mixed_moments_converge ν' p a' μ' hμ').2
  simp only [mixedMoment_rescale] at hm
  simp only [mixedMoment,Fin.prod_const,hv.2.2,hv'.2.2,mul_one] at hm
  have he : ∀ n : ℕ, 0 < n → Even n → WordRatio R R' 1 n := by
    intro n hn hne f hf u hu'
    rw [h n hn hne f hf u hu']
    obtain ⟨k,hk⟩ := hne
    have hc : c^n = 1 := by
      rw [hk,← two_mul,pow_mul,← hm,one_pow]
    rw [← Complex.ofReal_pow,hc,Complex.ofReal_one,one_pow]
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_rescale_of_words hμ hR hμ' hR' he,ProbabilityMeasure.toMeasure_map]
  simp only [one_smul]
  exact Measure.map_id

end UniqueCFT.Magnetic
end
