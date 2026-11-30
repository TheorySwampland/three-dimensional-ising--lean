module

public import NonzeroQFT.AngularDensity
public import NonzeroQFT.AngularPeriod
public import NonzeroQFT.AngularRigidity
public import NonzeroQFT.AngularTransfer
public import NonzeroQFT.OddMoment

import Mathlib.Analysis.Complex.CauchyIntegral

/-! The separated angular estimate implies proper rotations for joint moments represented
by densities. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter Function MeasureTheory Set

/-- The separated-point angular estimate in `rotation-audit.md`, §4 and §8. For each
coordinate plane and positive even order, a dense family of separated configurations
has entire rotation orbits with the growth envelope (A50). The bound can vary with the
configuration because the complex orbits are used pointwise. -/
def HasSeparatedAngularGrowth (K : CorrelationKernel) : Prop :=
  ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j),
    ∃ good : Set (Config 2 n), good ⊆ {x | Injective x} ∧ {x | Injective x} ⊆ closure good ∧
      ∀ x ∈ good, ∃ (F : ℂ → ℂ) (C : ℝ), 0 ≤ C ∧ Differentiable ℂ F ∧
        (∀ θ : ℝ, F (θ : ℂ) =
          (K n (rotationConfigEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ) x) : ℂ)) ∧
        (∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))

/-- Entire angular rigidity on a dense family extends by continuity to every separated
configuration in the given plane. -/
theorem density_planeRotation_invariant_of_orbit
    {K : CorrelationKernel} {n : ℕ} (i j : Fin 3) (hij : i ≠ j)
    (good : Set (Config 2 n)) (hsub : good ⊆ {x | Injective x})
    (hdense : {x | Injective x} ⊆ closure good)
    (hg : ∀ x ∈ good, ∃ (F : ℂ → ℂ) (C : ℝ), 0 ≤ C ∧ Differentiable ℂ F ∧
      (∀ t : ℝ, F (t : ℂ) =
        (K n (rotationConfigEquiv (planeRotation i j t) (planeRotation_orthogonal hij t) x) : ℂ)) ∧
      (∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|)))
    (hcontinuous : ContinuousOn (K n) {x | Injective x})
    (hquarter : ∀ x : Config 2 n, Injective x →
      K n (rotationConfigEquiv (planeRotation i j (Real.pi / 2))
        (planeRotation_orthogonal hij (Real.pi / 2)) x) = K n x)
    (θ : ℝ) (x : Config 2 n) (hx : Injective x) :
    K n (rotationConfigEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ) x) =
      K n x := by
  let R (t : ℝ) := rotationConfigEquiv (n := n) (planeRotation i j t) (planeRotation_orthogonal hij t)
  have hsep (t : ℝ) {y : Config 2 n} (hy : Injective y) : Injective (R t y) :=
    (rotationPointEquiv (planeRotation i j t) (planeRotation_orthogonal hij t)).injective.comp hy
  have hconst : EqOn (K n ∘ R θ) (K n) good := by
    intro y hy
    obtain ⟨F, C, hC, hF, hreal, hbound⟩ := hg y hy
    have hperiod : Periodic (fun t : ℝ => F (t : ℂ)) (Real.pi / 2) := by
      intro t
      have hcompose : R (t + Real.pi / 2) y = R (Real.pi / 2) (R t y) := by
        rw [add_comm t]
        simp only [R, rotationConfigEquiv_apply, planeRotation_add hij, Matrix.mulVec_mulVec]
      change F ((t + Real.pi / 2 : ℝ) : ℂ) = F (t : ℂ)
      rw [hreal, hreal]
      change (K n (R (t + Real.pi / 2) y) : ℂ) = (K n (R t y) : ℂ)
      rw [hcompose, hquarter (R t y) (hsep t (hsub hy))]
    have hper := periodic_of_real_periodic (Complex.analyticOnNhd_univ_iff_differentiable.2 hF)
      hperiod
    apply Complex.ofReal_injective
    calc
      (K n (R θ y) : ℂ) = F (θ : ℂ) := (hreal θ).symm
      _ = F 0 := entire_eq_of_quarterTurn_of_angular_bound hC hF hper hbound θ
      _ = (K n y : ℂ) := by
        simpa only [Complex.ofReal_zero, rotationConfigEquiv_apply, planeRotation_zero hij,
          Matrix.one_mulVec] using hreal 0
  have hcR : ContinuousOn (K n ∘ R θ) {y | Injective y} :=
    hcontinuous.comp (R θ).continuous.continuousOn (fun y hy => hsep θ hy)
  exact (hconst.of_subset_closure hcR hcontinuous hsub hdense) hx

/-- Apply the fixed-order angular rigidity theorem to a kernel having angular profiles
at every positive even order. -/
theorem HasSeparatedAngularGrowth.density_planeRotation_invariant
    {K : CorrelationKernel} (h : HasSeparatedAngularGrowth K)
    {n : ℕ} (hn : 0 < n) (he : Even n) (i j : Fin 3) (hij : i ≠ j)
    (hcontinuous : ContinuousOn (K n) {x | Injective x})
    (hquarter : ∀ x : Config 2 n, Injective x →
      K n (rotationConfigEquiv (planeRotation i j (Real.pi / 2))
        (planeRotation_orthogonal hij (Real.pi / 2)) x) = K n x)
    (θ : ℝ) (x : Config 2 n) (hx : Injective x) :
    K n (rotationConfigEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ) x) =
      K n x := by
  obtain ⟨good, hsub, hdense, hg⟩ := h n hn he i j hij
  exact density_planeRotation_invariant_of_orbit i j hij good hsub hdense hg hcontinuous hquarter θ x hx

/-- Exact lattice quarter-turn symmetry fixes the continuous density off the diagonals.
Angular rigidity supplies all angles there, and Lebesgue change of variables transfers
this pointwise equality to the joint distribution. -/
theorem HasSeparatedAngularGrowth.planeRotation_invariant
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {K : CorrelationKernel} {l : Filter ℕ} [l.NeBot] (h : HasSeparatedAngularGrowth K)
    (hd : HasSeparatedMomentDensity M K)
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ k, 0 < a k)
    (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (n : ℕ) (f : Test 2 n)
    (hcomp : HasCompactSupport (f : Config 2 n → ℂ))
    (hsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    M n (rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f) = M n f := by
  by_cases hzero : n = 0
  · subst n
    have htest : rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f = f :=
      SchwartzMap.ext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [htest]
  rcases Nat.even_or_odd n with he | ho
  · have hn := Nat.pos_of_ne_zero hzero
    have hqmom (g : Test 2 n) : M n (rotationTestCLM (planeRotation i j (Real.pi / 2))
        (planeRotation_orthogonal hij (Real.pi / 2)) g) = M n g := by
      have htestzero : rotationTestCLM (planeRotation i j 0) (planeRotation_orthogonal hij 0) g = g :=
        SchwartzMap.ext fun x => by
          simp only [rotationTestCLM_apply, planeRotation_zero hij, Matrix.one_mulVec]
      simpa only [zero_add, htestzero] using hc.planeRotation_periodic ha i j hij n g 0
    have hquarter (x : Config 2 n) (hx : Injective x) :=
      hd.density_rotation_invariant hn he (planeRotation i j (Real.pi / 2))
        (planeRotation_orthogonal hij (Real.pi / 2)) (fun g _ _ => hqmom g) hx
    have hpw := h.density_planeRotation_invariant hn he i j hij (hd n hn he).1 hquarter θ
    let R := rotationConfigEquiv (n := n) (planeRotation i j θ) (planeRotation_orthogonal hij θ)
    rw [(hd.rotated_integral hn he _ _ f hcomp hsep).2, ((hd n hn he).2 f hcomp hsep).2]
    apply integral_congr_ae
    filter_upwards [ae_injective_config n] with x hx
    have hxR : Injective (R.symm x) :=
      (rotationPointEquiv (planeRotation i j θ) (planeRotation_orthogonal hij θ)).symm.injective.comp hx
    have hR := hpw (R.symm x) hxR
    change K n (R (R.symm x)) = K n (R.symm x) at hR
    rw [R.apply_symm_apply] at hR
    rw [← hR]
  · rw [hc.eq_zero_of_odd ho, hc.eq_zero_of_odd ho]

/-- The separated moment distribution is invariant under every proper rotation. -/
theorem HasSeparatedAngularGrowth.rotation_invariant_on_separated_tests
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ}
    {M : MomentDistribution} {K : CorrelationKernel} {l : Filter ℕ} [l.NeBot]
    (h : HasSeparatedAngularGrowth K) (hd : HasSeparatedMomentDensity M K)
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ k, 0 < a k)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1)
    (f : Test 2 n) (hcomp : HasCompactSupport (f : Config 2 n → ℂ))
    (hsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    M n (rotationTestCLM Q hQ f) = M n f := by
  let P (m : ℕ) (g : Test 2 m) := HasCompactSupport (g : Config 2 m → ℂ) ∧
    Disjoint (tsupport (g : Config 2 m → ℂ)) (coincidenceLocus 2 m)
  exact rotationTestCLM_invariant_of_planeRotation_on M P
    (fun _ A hA _ hg => rotationTestCLM_compact_separated A hA hg.1 hg.2)
    (fun i j hij θ m g hg => h.planeRotation_invariant hd hc ha i j hij θ m g hg.1 hg.2)
    n Q hQ hdet f ⟨hcomp, hsep⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
