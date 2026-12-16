module

public import UniqueCFT.Field.Spectrum.Cone
public import UniqueCFT.Field.Spectrum.Fourier

/-! R5 on successive differences annihilates every negative-frequency
time smearing between two GNS word vectors, including the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap InnerProductSpace

variable {d n : ℕ} [NeZero d] (R : WightmanFamily d)
  {e : Point d} (he : e ∈ closedFutureCone d)
  {f : 𝓢(ℝ, ℂ)} (hf : ∀ t : ℝ, 0 ≤ t → f t = 0)

include he hf in
theorem spectral_gap (i : Fin n) (g : Test d (n+1)) :
    (∫ t : ℝ, 𝓕 f t * R.W (n+1)
      (SchwartzMap.compSubConstCLM ℝ (tailShift (i.val+1) (t • e)) g)) = 0 := by
  obtain ⟨w,hw,hlin,hred,hsupp⟩ := R.axioms.spectral n
  let L : Test d n →L[ℂ] ℂ := ⟨⟨⟨w, hlin.map_add⟩, hlin.map_smul⟩, hw⟩
  obtain ⟨u,hu,_⟩ := hred g
  have hshift (t : ℝ) :
      R.W (n+1) (SchwartzMap.compSubConstCLM ℝ (tailShift (i.val+1) (t • e)) g) =
        L (SchwartzMap.compSubConstCLM ℂ (t • jump i e) u) := by
    obtain ⟨v,hv,hev⟩ := hred (SchwartzMap.compSubConstCLM ℝ (tailShift (i.val+1) (t • e)) g)
    have hj : jump i (t • e) = t • jump i e := by
      ext j μ
      by_cases h : j = i <;> simp [jump, h]
    rw [hev]
    apply congrArg w
    apply SchwartzMap.ext
    intro ξ
    rw [hv, integrateBasepoint_shift, hj, SchwartzMap.compSubConstCLM_apply, hu]
  obtain ⟨v,hv,hsm⟩ := smear_multiplier (jump i e) f u
  simp_rw [hshift]
  rw [← hsm L]
  apply hsupp
  intro q hq
  by_contra! hn
  exact hq (by rw [hv, hf _ (jump_pair i he q hn), zero_mul])

include hf in
theorem integral_negative : (∫ t : ℝ, 𝓕 f t) = 0 := by
  have h := hf 0 le_rfl
  conv_lhs at h =>
    rw [← fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq']
  simpa using h

include he hf in
theorem word_negative (u v : List (Letter d)) :
    (∫ t : ℝ, 𝓕 f t * ⟪vector R u, (timeGroup R e).U t (vector R v)⟫_ℂ) = 0 := by
  by_cases hu : u = []
  · subst u
    have h (t : ℝ) : ⟪vector R [], (timeGroup R e).U t (vector R v)⟫_ℂ =
        ⟪vector R [], vector R v⟫_ℂ := by
      conv_rhs => rw [← inner_translation R (t • e)]
      exact congrArg (fun x => ⟪x, translation R (t • e) (vector R v)⟫_ℂ)
        (translation_vacuum R (t • e)).symm
    simp_rw [h, integral_mul_const, integral_negative hf, zero_mul]
  by_cases hv : v = []
  · subst v
    change (∫ t : ℝ, 𝓕 f t * ⟪vector R u, (timeGroup R e).U t (vacuum R)⟫_ℂ) = 0
    simp_rw [timeGroup_vacuum, integral_mul_const, integral_negative hf, zero_mul]
  simp_rw [timeGroup_vector, inner_vector, moment_tailShift]
  have h (m k : ℕ) (hpos : 0 < k) (hlt : k < m) (g : Test d m) :
      (∫ t : ℝ, 𝓕 f t * R.W m
        (SchwartzMap.compSubConstCLM ℝ (tailShift k (t • e)) g)) = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact spectral_gap R he hf ⟨k,by omega⟩ g
  exact h _ _ (by simpa using List.length_pos_iff.mpr hu)
    (by simp [List.length_pos_iff.mpr hv]) _

end UniqueCFT.GNS.Spectrum
end
