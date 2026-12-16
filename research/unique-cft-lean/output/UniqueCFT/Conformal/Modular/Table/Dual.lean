module

public import UniqueCFT.Conformal.Modular.Table.Jump
public import UniqueCFT.Lattice.Planar.Dual
public import UniqueCFT.Lattice.Planar.Physical

/-! A disk and its exterior are mutual commutants except possibly at
countably many radii. The countability argument takes place on the
separable magnetic plane before transport to the spacetime net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra
open UniqueCFT.Modular.Table
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)

include hμ

theorem ball_dual_of_regular (z : ℂ) {R : ℝ} (hR : 0 < R)
    (hr : RightRegular (fun t => D.net (ball z t)) R) :
    (D.net (ball z R)).commutant ≤ D.net (closedBall z R)ᶜ := by
  have h : (D.net (closedBall z R)ᶜ).commutant ≤ D.net (ball z R) := by
    apply hr.2
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hc⟩ := Patch.covers_compact isOpen_ball
      (nonempty_ball.mpr (hR.trans hs)) (closedBall_subset_ball hs)
      (isCompact_closedBall z R)
    rw [← closure_ball z hR.ne'] at hc ⊢
    exact (D.dual (ν := ν) hμ u hc).trans (D.system.stage_le (i := u) hu)
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti h

theorem countable_ball_exception (z : ℂ) :
    {R : ℝ | 0 < R ∧ ¬ (D.net (ball z R)).commutant ≤ D.net (closedBall z R)ᶜ}.Countable := by
  let := space_separable globalGerm μ.toMeasure
  have hm : Monotone (fun t => D.net (ball z t)) :=
    fun _ _ h => D.isotone (ball_subset_ball h)
  apply (countable_jump hm).mono
  intro R h hr
  exact h.2 (D.ball_dual_of_regular hμ z h.1 hr)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))

include hd

theorem countable_disk_exception :
    {R : ℝ | 0 < R ∧ ¬ (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖}}.Countable := by
  apply (D.countable_ball_exception (ν := ν) hμ 0).mono
  intro R h
  refine ⟨h.1, fun hr => h.2 ?_⟩
  have he : {z : ℂ | R < ‖z‖} = (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    simp [mem_closedBall]
  rw [he, ← planeNet_disk, D.represent_planeNet_eq (ν := ν) hμ e hd,
    Function.comp_apply, Function.comp_apply, D.openNet_eq isOpen_ball,
    D.openNet_eq isClosed_closedBall.isOpen_compl, represent_commutant]
  exact represent_mono e hr

theorem disk_dual : ∀ᵐ R : ℝ, 0 < R →
    (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖} := by
  exact ae_iff.mpr (measure_mono_null
    (fun _ h => not_imp.mp h) ((D.countable_disk_exception (ν := ν) hμ e hd).measure_zero volume))

end UniqueCFT.Entropy.Planar.Records
end
