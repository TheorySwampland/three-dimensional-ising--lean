module

public import UniqueCFT.Field.Spectrum.Product
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A half-line functional calculus on compact frequency packets.
Positivity of squares and a smooth square root above the spectral
threshold give the sharp sup bound directly on the vacuum Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open scoped ContDiff SchwartzMap ComplexConjugate InnerProductSpace Topology
open Filter

private theorem positive_root (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ ∀ t, ε ≤ d t → (s t)^2 = d t := by
  let p := fun t => Real.smoothTransition (d t / ε)
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp (hd.div_const ε)
  let g := fun t => p t * d t + (1 - p t) * ε
  have hg : ContDiff ℝ ∞ g :=
    (hp.mul hd).add ((contDiff_const.sub hp).mul contDiff_const)
  have hpos (t : ℝ) : 0 < g t := by
    by_cases h : d t ≤ 0
    · have he : p t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg h hε.le)
      simpa only [g, he, zero_mul, sub_zero, one_mul, zero_add] using hε
    · have ht := lt_of_not_ge h
      have hn : 0 ≤ p t := Real.smoothTransition.nonneg _
      have hl : p t ≤ 1 := Real.smoothTransition.le_one _
      rcases hn.eq_or_lt with h₁ | h₁
      · simpa only [g, ← h₁, zero_mul, sub_zero, one_mul, zero_add] using hε
      exact add_pos_of_pos_of_nonneg (mul_pos h₁ ht) (mul_nonneg (sub_nonneg.mpr hl) hε.le)
  refine ⟨fun t => Real.sqrt (g t), hg.sqrt (fun t => (hpos t).ne'), fun t ht => ?_⟩
  have hp₁ : p t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr ht)
  rw [Real.sq_sqrt (hpos t).le]
  simp [g, hp₁]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : OneParameterUnitaryGroup E}

theorem packet_congr (hU : PositiveSpectrum U) {f g : TestLine}
    (he : ∀ t : ℝ, 0 ≤ t → f t = g t) : packet U f = packet U g := by
  have h := hU (f - g) (fun t ht => by rw [sub_apply, he t ht, sub_self])
  rwa [map_sub, sub_eq_zero] at h

private theorem bound_square (hU : PositiveSpectrum U) (x : E)
    {f g h : TestLine} {a : ℝ}
    (he : ∀ t : ℝ, 0 ≤ t → ‖h t‖^2 + ‖g t‖^2 = a * ‖f t‖^2) :
    ‖packet U g x‖^2 ≤ a * ‖packet U f x‖^2 := by
  have hp : packet U (squareAmp h + squareAmp g) = packet U ((a : ℂ) • squareAmp f) := by
    apply packet_congr hU
    intro t ht
    simp only [add_apply, smul_apply, squareAmp_apply, smul_eq_mul,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    exact_mod_cast he t ht
  rw [map_add, map_smul] at hp
  have hh := congrArg (fun A : E →L[ℂ] E => ⟪x,A x⟫_ℂ) hp
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right,
    ← inner_packet_square] at hh
  have hreal : ‖packet U h x‖^2 + ‖packet U g x‖^2 = a * ‖packet U f x‖^2 := by
    have hv := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.re_ofReal_mul] at hv
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact hv
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hreal

/-- A smooth multiplier need only be bounded on the packet's nonnegative
frequency support. -/
theorem packet_bound (hU : PositiveSpectrum U) (x : E)
    {f g : TestLine} (hc : HasCompactSupport (f : ℝ → ℂ))
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (he : ∀ t : ℝ, 0 ≤ t → g t = u t * f t)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t : ℝ, 0 ≤ t → f t ≠ 0 → ‖u t‖ ≤ C) :
    ‖packet U g x‖ ≤ C * ‖packet U f x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  have hsq (ε : ℝ) (hε : 0 < ε) :
      ‖packet U g x‖^2 ≤ (C^2 + ε) * ‖packet U f x‖^2 := by
    obtain ⟨s,hs,hse⟩ := positive_root (fun t => C^2 + ε - ‖u t‖^2)
      (contDiff_const.sub (ContDiff.norm_sq ℂ hu)) hε
    have hh : HasCompactSupport (fun t => (s t : ℂ) * f t) := hc.mul_left
    let v : TestLine := hh.toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hs).mul (f.smooth _))
    refine bound_square hU x (h := v) fun t ht => ?_
    change ‖(s t : ℂ) * f t‖^2 + ‖g t‖^2 = _
    rw [he t ht, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    by_cases hf : f t = 0
    · simp [hf]
    have hl := (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb t ht hf)
    rw [hse t (by linarith)]
    ring
  have ht := (tendsto_const_nhds (x := C^2)).add (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi (0:ℝ)) tendsto_id)
  have hv := ht.mul_const (‖packet U f x‖^2)
  simp only [add_zero] at hv
  exact ge_of_tendsto hv (eventually_mem_nhdsWithin.mono fun ε hε => hsq ε hε)

end UniqueCFT.GNS.Spectrum
end
