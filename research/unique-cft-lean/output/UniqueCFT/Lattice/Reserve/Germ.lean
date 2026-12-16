module

public import UniqueCFT.Lattice.Reserve.Event
public import UniqueCFT.Entropy.Transfer.GermField
import Mathlib.Tactic.FinCases

/-! Two separated planar germs retain the bulk lower bound on event probabilities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open Set MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

theorem lift_dist (w z : ℂ) :
    dist (planeLift w) (planeLift z) ≤ dist w z ∧
    dist w z ≤ 2 * dist (planeLift w) (planeLift z) := by
  constructor
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    fin_cases i
    · simp [planeLift]
    · simpa [planeLift, Real.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (w - z)
    · simpa [planeLift, Real.dist_eq, dist_eq_norm] using Complex.abs_im_le_norm (w - z)
  · rw [dist_eq_norm w z, two_mul]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hre := dist_le_pi_dist (planeLift w) (planeLift z) 1
    have him := dist_le_pi_dist (planeLift w) (planeLift z) 2
    simpa [planeLift, Real.dist_eq] using add_le_add hre him

theorem germ_inside (z : ℂ) {r : ℝ} (hr : 0 < r) :
    localGerm (ball z (r / 2)) ≤ localField (closedBall (planeLift z) r) := by
  refine (localGerm_le_planeGerm _).trans
    ((planeGerm_le_localField _ (half_pos hr)).trans (localField_mono ?_))
  intro x hx
  obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := mem_thickening_iff.mp hx
  apply mem_closedBall.mpr
  have h := (lift_dist w z).1.trans_lt (mem_ball.mp hw)
  exact (dist_triangle x (planeLift w) (planeLift z)).trans (by linarith)

theorem germ_outside (z : ℂ) {R : ℝ} (hR : 0 < R) :
    localGerm (ball z R)ᶜ ≤ localField (ball (planeLift z) (R / 4))ᶜ := by
  refine (localGerm_le_planeGerm _).trans
    ((planeGerm_le_localField _ (show 0 < R / 4 by positivity)).trans (localField_mono ?_))
  intro x hx h
  obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := mem_thickening_iff.mp hx
  apply hw
  apply mem_ball.mpr
  have hm := dist_triangle (planeLift w) x (planeLift z)
  rw [dist_comm _ x] at hm
  linarith only [hm, (lift_dist w z).2, hd, mem_ball.mp h]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- At small fixed radius every nonnull germ event has positive conditional
probability given any exterior germ at the original radius. -/
theorem exists_germ_lower (hμ : IsSubsequentialScalingLimit ν p a μ)
    (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ s t,
      MeasurableSet[localGerm (ball z r)] s → MeasurableSet[localGerm (ball z R)ᶜ] t →
      μ.toMeasure.real s * μ.toMeasure.real t ≤ 2 * μ.toMeasure.real (s ∩ t) := by
  obtain ⟨r, hr, hs, he⟩ := exists_event_lower hμ (planeLift z)
    (show 0 < R / 4 by positivity)
  exact ⟨r / 2, half_pos hr, by linarith, fun s t hu hv =>
    he s t (germ_inside z hr s hu) (germ_outside z hR t hv)⟩

/-- Nontriviality of every disk germ, without a choice of its observable. -/
def NontrivialGerm (μ : FieldLaw) : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∃ A : Set TemperedField,
    MeasurableSet[localGerm (ball z r)] A ∧ μ.toMeasure A ≠ 0 ∧ μ.toMeasure Aᶜ ≠ 0

def Visible (μ : FieldLaw) (U : Set ℂ) (s : Set TemperedField) : Prop :=
  ∀ t, MeasurableSet[localGerm Uᶜ] t → μ.toMeasure (t ∩ s) = 0 → μ.toMeasure t = 0

theorem exists_split (hμ : IsSubsequentialScalingLimit ν p a μ) (h : NontrivialGerm μ)
    (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ s : Set TemperedField, MeasurableSet[localGerm (ball z R)] s ∧
      Visible μ (ball z R) s ∧ Visible μ (ball z R) sᶜ := by
  obtain ⟨r, hr, hrR, he⟩ := exists_germ_lower hμ z hR
  obtain ⟨s, hs, hs₁, hs₂⟩ := h z r hr
  have hv (u : Set TemperedField) (hu : MeasurableSet[localGerm (ball z r)] u)
      (hn : μ.toMeasure u ≠ 0) : Visible μ (ball z R) u := by
    intro t ht hnull
    have hl := he u t hu ht
    rw [Set.inter_comm, (measureReal_eq_zero_iff).mpr hnull, mul_zero] at hl
    have heq := le_antisymm hl (mul_nonneg measureReal_nonneg measureReal_nonneg)
    exact (measureReal_eq_zero_iff).mp ((mul_eq_zero.mp heq).resolve_left
      (fun hzero => hn ((measureReal_eq_zero_iff).mp hzero)))
  exact ⟨s, localGerm_mono (ball_subset_ball hrR.le) _ hs, hv s hs hs₁, hv sᶜ hs.compl hs₂⟩

end UniqueCFT.Coupling.Reserve

end
