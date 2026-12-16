module

public import UniqueCFT.Entropy.Kosaki.Commutation
public import UniqueCFT.Entropy.Kosaki.Identification
public import UniqueCFT.Entropy.Kosaki.Localization

/-! A sufficient localization criterion stated entirely on exterior
words, limiting commutants and dense word families. Neither the bounded
sequence nor its weak limit is supplied with physical convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Fiber PulseWord.Algebra
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {x : E →L[ℝ] E} {q : ℝ} {k : ℕ → ℕ}

theorem DensityRecovery.subsequence (h : DensityRecovery M (StrongApproximation J) x q)
    (hk : StrictMono k) :
    DensityRecovery (fun n => M (k n)) (StrongApproximation (fun n => J (k n))) x q := by
  intro η hη
  obtain ⟨m, a, f, l, w, hl, hw, he, hq⟩ := h η hη
  exact ⟨m, fun n => a (k n), fun n => f (k n), l, w,
    fun i => (hl i).subsequence hk, fun i j => (hw i j).subsequence hk,
    hk.tendsto_atTop.eventually he, hq⟩

variable [∀ n, DecidableEq (B n)] [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    [CompleteSpace E] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : (E →L[ℝ] E) →ₗ[ℝ] ℝ} {v : E} {Ω : H} {P Q : VonNeumannAlgebra H}

/-- Exterior generators have strong adjoint approximations supported
outside the two local regions at every sufficiently fine lattice. -/
def ExteriorWords (J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n))
    (W : Set (E →L[ℝ] E)) : Prop :=
  ∀ y ∈ W, ∃ Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n),
    StrongAction (StrongApproximation J) Y y ∧
    StrongAction (StrongApproximation J) (fun n => adjoint (Y n)) (adjoint y) ∧
    ∀ᶠ n in atTop, ∀ T : Matrix (U n × V n) (U n × V n) ℝ,
      Commute (Y n) (act (B n × C n) T)

/-- Strong comparison words on a slightly larger region. In addition
to the original linear test we only need density of words for the two
products occurring in the quadratic minorant. -/
def JointWords (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n))
    (r : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (x : E →L[ℝ] E) : Prop :=
  WordPairing M (StrongApproximation J) x (r x) ∧
    ∀ η : ℝ, 0 < η →
      ∃ (Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
        DoubleSpace (U n) (V n) (B n) (C n)) (y : E →L[ℝ] E),
      PreservesBoundary Y ∧ StrongAction (StrongApproximation J) Y y ∧
      r ((adjoint (x - y)).comp (x - y)) ≤ η ∧
      WordPairing M (StrongApproximation J) ((adjoint y).comp x) (r ((adjoint y).comp x)) ∧
      WordPairing M (StrongApproximation J) ((adjoint y).comp y) (r ((adjoint y).comp y))

/-- The net-specific input is an inclusion of the commutant in the
trial closure and approximation of its joint-state products by words.
The finite density approximation is common to all tests. -/
theorem LocalizedTests.of_commutant (hρ : ∀ n, (ρ n).trace = 1)
    {W : Set (E →L[ℝ] E)} (hw : ExteriorWords J W)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M (StrongApproximation J) δ))
    (hj : ∀ x ∈ Set.centralizer W, JointWords M J r x)
    (ht : ∀ x ∈ Set.centralizer W,
      TrialClosure Ω P Q (r x) (r ((adjoint x).comp x)) (‖adjoint x v‖ ^ 2)) :
    LocalizedTests M J r v Ω P Q := by
  intro T _ k hk x
  dsimp only
  intro hx
  have hm : x ∈ Set.centralizer W := by
    apply hx.mem_centralizer
    intro y hy
    obtain ⟨Y, hY, hA, hc⟩ := hw y hy
    refine ⟨fun n => Y (k n), hY.subsequence hk, hA.subsequence hk, ?_⟩
    filter_upwards [hk.tendsto_atTop.eventually hc] with n hn
    exact hn (T (k n))
  obtain ⟨hl, hcmp⟩ := hj x hm
  refine ⟨(hl.recover hρ ha).subsequence hk, ?_, ht x hm⟩
  apply jointRecovery_of_density (preservesBoundary_act (fun n => T (k n)))
  intro η hη
  obtain ⟨Y, y, hb, hy, he, h₁, h₂⟩ := hcmp η hη
  exact ⟨fun n => Y (k n), y, fun n => hb (k n), hy.subsequence hk, he,
    (h₁.recover hρ ha).subsequence hk, (h₂.recover hρ ha).subsequence hk⟩

end UniqueCFT.Entropy.Kosaki
end
