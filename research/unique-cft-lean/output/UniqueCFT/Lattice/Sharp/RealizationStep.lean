module

public import UniqueCFT.Analysis.Coupling.Approximation
public import UniqueCFT.Field.Coupling.Magnetic
public import UniqueCFT.Field.Coupling.Local
public import UniqueCFT.Lattice.Sharp.Window

/-!
# Smooth approximation in a common realization

At each fixed precision a single smooth magnetic probe approximates the
window with small exceptional probability. The probability is estimated
under the original spin law before transferring to the common space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Sharp
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {spin : ℕ → Space → SpinConfiguration}
    {g : RealTest} {h ε : ℝ} {k : Site}

private theorem exceptional_sites (ν : CriticalState) (p : NormalizationTest)
    {b : ℝ} (hb : 0 < b) (he : 0 < ε)
    {T : Finset Site}
    (hbound : (∫ σ, |windowSpin ν p b T σ - normalizedMagnetization ν p b σ g| ∂ν.val.toMeasure)
      ≤ (ε / 2) ^ 2) (S : Space → SpinConfiguration)
    (hS : MeasurePreserving S (law μ) ν.val.toMeasure) :
    (law μ).real {ω | ε / 2 ≤ dist (windowSpin ν p b T (S ω))
      (normalizedMagnetization ν p b (S ω) g)} ≤ ε / 2 := by
  let F (σ : SpinConfiguration) := dist (windowSpin ν p b T σ)
    (normalizedMagnetization ν p b σ g)
  have hc : Continuous F := by
    apply (continuous_windowSpin _ _ _ _).dist
    exact (continuous_eval_const g).comp ((continuous_const_smul _).comp
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.continuous_rawMagnetization hb))
  have hm : MeasurableSet {σ | ε / 2 ≤ F σ} := measurableSet_le measurable_const hc.measurable
  change (law μ).real (S ⁻¹' {σ | ε / 2 ≤ F σ}) ≤ _
  rw [hS.measureReal_preimage hm.nullMeasurableSet]
  apply (mul_le_mul_iff_right₀ (half_pos he)).mp
  rw [← sq]
  exact (mul_meas_ge_le_integral_of_nonneg (ε := ε / 2)
    (Eventually.of_forall fun _ => dist_nonneg)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).trans
      (by simpa only [F, Real.dist_eq] using hbound)

theorem eventually_window_close (ha : IsVanishingMesh a)
    (hspin : ∀ n, MeasurePreserving (spin n) (law μ) ν.val.toMeasure)
    (he : 0 < ε)
    (hbound : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      (∫ σ, |windowSpin ν p b (tile b h k) σ - normalizedMagnetization ν p b σ g| ∂ν.val.toMeasure)
        ≤ (ε / 2) ^ 2)
    (ht : ∀ᵐ ω ∂law μ, Tendsto (fun n => normalizedMagnetization ν p (a n) (spin n ω) g)
      atTop (𝓝 (ω.1 g))) :
    ∀ᶠ n in atTop, (law μ).real {ω |
      ε ≤ dist (windowSpin ν p (a n) (tile (a n) h k) (spin n ω)) (ω.1 g)} ≤ ε := by
  let X n ω := windowSpin ν p (a n) (tile (a n) h k) (spin n ω)
  let Y n ω := normalizedMagnetization ν p (a n) (spin n ω) g
  let Z (ω : Space) := ω.1 g
  have hy (n : ℕ) : Measurable (Y n) :=
    (continuous_eval_const g : Continuous (fun ω : TemperedField => ω g)).measurable.comp
      ((normalized_measurable ν p (ha.1 n)).comp (hspin n).measurable)
  have hyz : TendstoInMeasure (law μ) Y atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hy n).aestronglyMeasurable) ht
  have hyz' := (tendstoInMeasure_iff_measureReal_dist.mp hyz _ (half_pos he)).eventually_le_const
    (half_pos he)
  have ha' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  filter_upwards [ha'.eventually hbound, hyz'] with n hn hy'
  have hx := exceptional_sites ν p (ha.1 n) he hn (spin n) (hspin n)
  let A := {ω | ε / 2 ≤ dist (X n ω) (Y n ω)}
  let B := {ω | ε / 2 ≤ dist (Y n ω) (Z ω)}
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le A B).trans
    ((add_le_add hx hy').trans_eq (add_halves ε)))
  intro ω hω
  by_cases hxy : ε / 2 ≤ dist (X n ω) (Y n ω)
  · exact Or.inl hxy
  · refine Or.inr (show ε / 2 ≤ dist (Y n ω) (Z ω) from ?_)
    change ε ≤ dist (X n ω) (Z ω) at hω
    linarith only [hω, not_le.mp hxy, dist_triangle (X n ω) (Y n ω) (Z ω)]

end UniqueCFT.Coupling

end
