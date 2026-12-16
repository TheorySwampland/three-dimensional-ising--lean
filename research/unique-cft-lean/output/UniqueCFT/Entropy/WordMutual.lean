module

public import UniqueCFT.Entropy.WordFactor
public import UniqueCFT.Entropy.Kosaki.Sandwich
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith

/-!
# Mutual information with a finite side

These definitions use the variational integral directly. The uniform
reference vector gives an integrable envelope for any commuting second
algebra, with a bound independent of that second algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set Filter MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P Q : VonNeumannAlgebra H} {Ω : H}

/-- The pointwise supremum of the affine objectives is convex. -/
theorem resolvent_convex (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) :
    ConvexOn ℝ (Ioi 0) (resolvent Ω A B) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro s hs t ht x y hx hy hxy
  simp only [smul_eq_mul]
  apply ciSup_le
  intro u
  calc
    _ = x * u.objective Ω s + y * u.objective Ω t := by
      unfold Trial.objective
      have e := congrArg (fun a : ℝ => a *
        (2 * (inner ℂ Ω (u.joint Ω)).re - ‖u.reference Ω‖ ^ 2)) hxy
      linarith only [e]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (u.le_resolvent hΩ hs) hx)
      (mul_le_mul_of_nonneg_left (u.le_resolvent hΩ ht) hy)

theorem resolvent_continuous (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) :
    ContinuousOn (resolvent Ω A B) (Ioi 0) :=
  (resolvent_convex hΩ A B).continuousOn isOpen_Ioi

theorem integrand_nonneg (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) {t : ℝ} (ht : 0 < t) :
    0 ≤ integrand (resolvent Ω A B) t :=
  sub_nonneg.mpr (resolvent_lower hΩ A B ht)

theorem integrand_continuous (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) :
    ContinuousOn (integrand (resolvent Ω A B)) (Ioi 0) := by
  refine (resolvent_continuous hΩ A B).sub
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
  intro x hx
  exact (add_pos one_pos (show 0 < x from hx)).ne'

theorem Factor.integrable (ha : Factor A) (hΩ : ‖Ω‖ = 1) (hab : Apart A B) :
    IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0) := by
  let := ha.orbit_finite Ω
  obtain ⟨K, _, hk⟩ := uniform_resolvent_bound Ω A
  refine (integrableOn_envelope K).mono_nonneg
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrand_nonneg hΩ A B ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrand_le_envelope ht (hk hab t ht) (resolvent_upper hΩ A B ht)

/-- Real finite-side mutual information. Its uses below require the
integrability supplied by `Factor.integrable` or a separate finite bound. -/
def mutualInfo (Ω : H) (A B : VonNeumannAlgebra H) : ℝ :=
  entropyIntegral (resolvent Ω A B)

theorem mutual_swap (hΩ : ‖Ω‖ = 1) (hab : Apart A B) :
    mutualInfo Ω A B = mutualInfo Ω B A := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact congrArg (fun x => x - 1/(1+t)) (resolvent_swap hΩ hab ht)

theorem mutual_nonneg (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) : 0 ≤ mutualInfo Ω A B :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => integrand_nonneg hΩ A B ht

theorem Factor.mutual_mono (ha : Factor A) (hΩ : ‖Ω‖ = 1) (hpq : P ≤ Q)
    (haq : Apart A Q) : mutualInfo Ω A P ≤ mutualInfo Ω A Q :=
  setIntegral_mono_on (ha.integrable hΩ (haq.mono le_rfl hpq))
    (ha.integrable hΩ haq) measurableSet_Ioi
    (fun _ ht => sub_le_sub (resolvent_mono hΩ le_rfl hpq ht) le_rfl)

/-- Finiteness is uniform over all commuting partners, even for a sequence
without any monotonicity. -/
theorem Factor.mutual_bounded (ha : Factor A) (hΩ : ‖Ω‖ = 1) :
    ∃ C : ℝ, ∀ {B : VonNeumannAlgebra H}, Apart A B → mutualInfo Ω A B ≤ C := by
  let := ha.orbit_finite Ω
  obtain ⟨K, _, hk⟩ := uniform_resolvent_bound Ω A
  refine ⟨∫ t in Ioi 0, envelope K t, ?_⟩
  intro B hab
  exact setIntegral_mono_on (ha.integrable hΩ hab) (integrableOn_envelope K)
    measurableSet_Ioi fun t ht => integrand_le_envelope ht (hk hab t ht) (resolvent_upper hΩ A B ht)

theorem Factor.testSequence (ha : Factor A) (hΩ : ‖Ω‖ = 1)
    {X : ℕ → VonNeumannAlgebra H} (hx : ∀ n, Apart A (X n)) :
    TestSequence (fun n => resolvent Ω A (X n)) where
  integrable n := ha.integrable hΩ (hx n)
  lower _ _ ht := resolvent_lower hΩ _ _ ht
  upper _ _ ht := resolvent_upper hΩ _ _ ht

end UniqueCFT.Entropy.PulseWord.Algebra
end
