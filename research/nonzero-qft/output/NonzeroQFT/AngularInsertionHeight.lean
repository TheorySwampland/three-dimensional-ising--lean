module

public import NonzeroQFT.AngularCutoffScale

/-! Quantitative passage from the two middle spectral insertions to a bound at a
fixed imaginary height. The endpoint tails are required only for real arguments. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Set Filter
open scoped Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- The raw size and endpoint-tail bounds give (A45) on the frontier and
(A46) on its real part along the same dyadic cutoff radii. -/
theorem angularInsertion_dyadic_bounds {U : Set ℂ} {q₀ c B M : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hM : 1 ≤ M)
    (v w : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → Op) (A : ℕ → Op)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hR : ∀ j, ‖A j‖ ≤ angularCutoffRadius q₀ c B j)
    (hlink : ∀ z ∈ closure U, ‖Q₁ z‖ ≤ 1 ∧ ‖Q₂ z‖ ≤ 1 ∧ ‖Q₃ z‖ ≤ 1)
    (hvw : ∀ z ∈ closure U, ‖v (-conj z)‖ ≤ M ∧ ‖w z‖ ≤ M)
    (hleft : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier U →
      ‖(A (j+1)-A j) ((Q₁ x).adjoint (v (-x)))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))))
    (hright : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier U →
      ‖(A (j+1)-A j) (Q₃ x (w x))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B)))) :
    (∀ j z, z ∈ frontier U →
      ‖angularInsertion v w Q₁ Q₂ Q₃ (A (j+1)) z - angularInsertion v w Q₁ Q₂ Q₃ (A j) z‖ ≤
        (6*M^2*(angularCutoffRatio q₀ c * B))*4^j) ∧
    (∀ j z, z ∈ frontier U → z.im = 0 →
      ‖angularInsertion v w Q₁ Q₂ Q₃ (A (j+1)) z - angularInsertion v w Q₁ Q₂ Q₃ (A j) z‖ ≤
        ((6*M^2*(angularCutoffRatio q₀ c * B))*4^j)*Real.exp (-Real.exp (4^j))) := by
  let R := angularCutoffRadius q₀ c B
  let K := angularCutoffRatio q₀ c * B
  have hM₀ := zero_le_one.trans hM
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans (angularCutoffRatio_one_le _ _)) hB.le
  have hRsq (j : ℕ) : R j ^ 2 = 4^j * K := angularCutoffRadius_sq q₀ c hB.le j
  have hRpos (j : ℕ) : 0 ≤ R j := (Real.sqrt_nonneg B).trans (angularCutoffRadius_ge_sqrt _ _ hB.le j)
  have hRsucc (j : ℕ) : ‖A (j+1)‖ ≤ 2 * R j := (hR _).trans_eq (angularCutoffRadius_succ ..)
  constructor
  · intro j z hz
    obtain ⟨hv,hw⟩ := hvw z (frontier_subset_closure hz)
    obtain ⟨h₁,h₂,h₃⟩ := hlink z (frontier_subset_closure hz)
    apply (angularInsertion_cutoff_rectangle z (hR j) (hRsucc j) h₁ h₂ h₃).trans
    calc
      _ ≤ (5*M*M)*(R j)^2 := by gcongr
      _ ≤ _ := by
        rw [hRsq]
        have h5 : 5*M*M ≤ 6*M^2 := by nlinarith [sq_nonneg M]
        calc
          _ ≤ (6*M^2)*(4^j*K) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = _ := by ring
  · intro j z hz him
    have heq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    let x := z.re
    have hx : (x : ℂ) ∈ frontier U := heq.symm ▸ hz
    obtain ⟨hv, hw⟩ := hvw (x : ℂ) (frontier_subset_closure hx)
    obtain ⟨h₁, h₂, h₃⟩ := hlink (x : ℂ) (frontier_subset_closure hx)
    have hv' : ‖(Q₁ x).adjoint (v (-x))‖ ≤ M :=
      ((Q₁ x).adjoint.le_opNorm _).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (by simpa using hv))
    have hw' : ‖Q₃ x (w x)‖ ≤ M :=
      ((Q₃ x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₃).trans hw)
    rw [← heq]
    apply (angularInsertion_cutoff_bottom (hA j) (hA (j+1)) x (hR j) (hRsucc j) h₂
      hv' hw' (hleft j x hx) (hright j x hx)).trans
    have hsmall := angularCutoffRadius_tail q₀ hc hB j
    calc
      _ ≤ 3*M*R j * ((2*R j) * Real.exp (-Real.exp (4^j))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity [hRpos j])
        exact mul_le_mul (mul_le_mul_of_nonneg_left (angularCutoffRadius_ge_sqrt _ _ hB.le j) (by norm_num : (0:ℝ) ≤ 2)) hsmall (Real.exp_nonneg _) (by positivity [hRpos j])
      _ = (6*M*(R j)^2) * Real.exp (-Real.exp (4^j)) := by ring
      _ ≤ _ := by
        rw [hRsq]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have h3 : 6*M ≤ 6*M^2 := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
        calc
          _ ≤ (6*M^2)*(4^j*K) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring

/-- The same uniform endpoint bound, the cutoff norm bound and the spectral tails
from (A36) imply the full (A48) rectangle estimate for an actual cutoff limit. -/
theorem norm_angularInsertion_limit_at_height
    {a freq b q₀ c B M : ℝ} (ha : 0 < a) (hfreq : 0 < freq) (hfreqa : freq*a = Real.pi/2)
    (hb : 0 < b) (hc : 0 < c) (hB : 0 < B) (hM : 1 ≤ M)
    (v w : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → Op) (A : ℕ → Op)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hR : ∀ j, ‖A j‖ ≤ angularCutoffRadius q₀ c B j)
    (hd : ∀ z ∈ closure (angularRectangle a (b+1)), DifferentiableAt ℂ v (-conj z) ∧
      DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ Q₁ z ∧ DifferentiableAt ℂ Q₂ z ∧
      DifferentiableAt ℂ Q₃ z)
    (hlink : ∀ z ∈ closure (angularRectangle a (b+1)), ‖Q₁ z‖ ≤ 1 ∧ ‖Q₂ z‖ ≤ 1 ∧ ‖Q₃ z‖ ≤ 1)
    (hvw : ∀ z ∈ closure (angularRectangle a (b+1)), ‖v (-conj z)‖ ≤ M ∧ ‖w z‖ ≤ M)
    (hleft : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier (angularRectangle a (b+1)) →
      ‖(A (j+1)-A j) ((Q₁ x).adjoint (v (-x)))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))))
    (hright : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier (angularRectangle a (b+1)) →
      ‖(A (j+1)-A j) (Q₃ x (w x))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))))
    {L : ℂ} (hlim : Tendsto (fun j => angularInsertion v w Q₁ Q₂ Q₃ (A j) (b*I)) atTop (𝓝 L)) :
    ‖L‖ ≤ (6*M^2*(angularCutoffRatio q₀ c * B)) *
      (1 + 20 * (1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) := by
  let R := angularCutoffRadius q₀ c B
  let K := angularCutoffRatio q₀ c * B
  have hM₀ := zero_le_one.trans hM
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans (angularCutoffRatio_one_le _ _)) hB.le
  have hRsq (j : ℕ) : R j ^ 2 = 4^j * K := angularCutoffRadius_sq q₀ c hB.le j
  let S := angularRectangle a (b+1)
  have hpt : (b : ℂ)*I ∈ closure S := by
    apply subset_closure
    change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
    simpa [Complex.mul_re, Complex.mul_im] using And.intro
      (And.intro (neg_lt_zero.mpr ha) ha) (And.intro hb (by linarith : b < b+1))
  apply angular_cutoff_limit_at_height ha hfreq hfreqa hb (by positivity)
    (fun j => angularInsertion v w Q₁ Q₂ Q₃ (A j)) hlim
  · obtain ⟨h₁,h₂,h₃⟩ := hlink _ hpt
    obtain ⟨hv,hw⟩ := hvw _ hpt
    apply (norm_angularInsertion_le _ _ h₁ h₂ h₃).trans
    calc
      _ ≤ M*M*(R 0)^2 := by gcongr; exact hR 0
      _ ≤ 6*M^2*K := by rw [hRsq]; simp; nlinarith [mul_nonneg (sq_nonneg M) hK]
  · intro j
    apply DifferentiableOn.diffContOnCl
    intro z hz
    obtain ⟨hv, hw, h₁, h₂, h₃⟩ := hd z hz
    exact ((differentiableAt_angularInsertion (A (j+1)) hv hw h₁ h₂ h₃).sub
      (differentiableAt_angularInsertion (A j) hv hw h₁ h₂ h₃)).differentiableWithinAt
  · exact (angularInsertion_dyadic_bounds hc hB hM v w Q₁ Q₂ Q₃ A hA hR hlink hvw hleft hright).1
  · exact (angularInsertion_dyadic_bounds hc hB hM v w Q₁ Q₂ Q₃ A hA hR hlink hvw hleft hright).2

end NonzeroQFT
end
