module

public import StressTensor.IsingIII.QuarterTurn.Word.Integral
public import StressTensor.IsingIII.QuarterTurn.Tube.Main
public import StressTensor.IsingIII.QuarterTurn.Path.Main
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
import UniqueCFT.Conformal.Domain.PlaneBoundaryCone
import UniqueCFT.Conformal.Modular.Bisognano.Boundary
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43WickRotateFourierLaplaceBridge
import Mathlib.MeasureTheory.Integral.Pi

/-! The tube vector at Wick-rotated ordered points is the strong
magnetic point vector. First match compact words on the joint spectrum,
then shrink the windows independently at each point. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Word

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace
open QFTInfra.Foundation.Minkowski (closedFutureCone)
open QFTInfra.WickRotationReconstruction (wickRotate)
open OSReconstruction

variable {n : ℕ} {X : Config 2 n} {u : ℕ → OrderedTest n}

theorem ordered_support (w : OrderedTest n) {x : Config 2 n}
    (hx : x ∈ tsupport (Wick.product w : Config 2 n → ℂ)) : Magnetic.Ordered x := by
  have h := (Wick.product_support w).2 hx
  exact ⟨fun i => (h i).1, fun i j hij => (h i).2 j hij⟩

theorem integrable_product (w : OrderedTest n) {g : Config 2 n → ℂ}
    (hg : ∀ x, Magnetic.Ordered x → ContinuousAt g x) :
    Integrable (fun x => Wick.product w x * g x) volume :=
  (continuous_of_tsupport fun x hx => (Wick.product w).continuous.continuousAt.mul
    (hg x (ordered_support w (tsupport_mul_subset_left hx)))).integrable_of_hasCompactSupport
      (Wick.product_support w).1.mul_right

theorem tendsto_product (hX : Magnetic.Ordered X) (hu : Magnetic.Narrows X u)
    {g : Config 2 n → ℂ} (hg : ∀ x, Magnetic.Ordered x → ContinuousAt g x) :
    Tendsto (fun k => ∫ x, Wick.product (u k) x * g x) atTop (𝓝 (g X)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp (hg X hX) (ε / 2) (half_pos hε))
  filter_upwards [eventually_all.mpr fun i => hu i δ hδ] with k hk
  let P := Wick.product (u k)
  have hi : Integrable (⇑P) volume :=
    P.continuous.integrable_of_hasCompactSupport (Wick.product_support _).1
  have hreal (x : Config 2 n) : ‖P x‖ = ∏ i, (u k).f i (x i) := by
    unfold P
    rw [Wick.product_apply, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.prod_nonneg fun i _ => (hk i).nonneg _
  have hm : (∫ x, ‖P x‖) = 1 := by
    simp_rw [hreal]
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ => (hk i).mass
  have hP : (∫ x, P x) = 1 := by
    have hw (x) : P x = (‖P x‖ : ℂ) := by rw [hreal]; exact Wick.product_apply _ _
    rw [integral_congr_ae (Eventually.of_forall hw), integral_complex_ofReal, hm,
      Complex.ofReal_one]
  have he : (∫ x, P x * (g x - g X)) = (∫ x, P x * g x) - g X := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_product _ hg) (hi.mul_const _), integral_mul_const,
      hP, one_mul]
  have hb (x : Config 2 n) : ‖P x * (g x - g X)‖ ≤ ‖P x‖ * (ε / 2) := by
    by_cases hx : P x = 0
    · simp [hx]
    have hx' : x ∈ Metric.closedBall X δ := by
      apply (dist_pi_le_iff hδ.le).mpr
      unfold P at hx
      rw [Wick.product_apply] at hx
      have hn := Complex.ofReal_ne_zero.mp hx
      exact fun i => (hk i).support (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))
    rw [norm_mul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hs hx').le (norm_nonneg _)
  have h := norm_integral_le_of_norm_le (hi.norm.mul_const (ε / 2)) (Eventually.of_forall hb)
  rw [he, integral_mul_const, hm, one_mul] at h
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

private theorem continuous_wick :
    Continuous (wickRotate (d := 2) (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hj : j = 0
  · simp only [wickRotate, hj, ite_true]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply 0).comp (continuous_apply i)))
  simp only [wickRotate, hj, ite_false]
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private theorem physics_value (ψ : Test 2 n) (p : Config 2 n) :
    Wick.physics ψ p =
      ∫ x, ψ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ)) := by
  have he := GNS.physicsFourier_integral ψ (flattenCLEquivReal n 3 p)
  have hp : GNS.flatPoint (flattenCLEquivReal n 3 p) = p :=
    (flattenCLEquivReal n 3).symm_apply_apply p
  rw [hp] at he
  exact he

private theorem matched_frequency {w : OrderedTest n} {ψ : Test 2 n}
    (hψ : Wick.Matches (Wick.orderedSource w) ψ) (p : Config 2 n)
    (hp : ∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) :
    Wick.physics ψ p =
      ∫ x, Wick.product w x *
        Complex.exp (Complex.I * ∑ i, ∑ j, (p i j : ℂ) * wickRotate x i j) := by
  have hpos : Wick.PositiveMomenta p := by
    intro i
    rw [Wick.momenta_time]
    simpa only [GNS.tailMomentum, Finset.sum_apply, Finset.sum_filter,
      Fin.le_iff_val_le_val] using (hp i).1
  rw [← Wick.frequency_momenta, hψ.representative _ hpos,
    section43FourierLaplaceIntegral_eq_wickRotatePhaseIntegral_of_mem_positiveEnergy _ _ _ _ hpos]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Wick.momenta, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, Wick.orderedSource]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenCLEquiv_apply, flattenCLEquivReal_apply, Equiv.symm_apply_apply,
    wickRotate, wickRotatePoint, mul_comm]

variable {A : Wick.Euclidean 2} {R : WightmanFamily 2}

/-- Smearing in the tube gives the original word for every ordered
test, including the empty word. -/
theorem smear (P : Wick.Pair A R) (w : OrderedTest n) (ξ : GNS.space R) :
    ⟪ξ, P.word w⟫_ℂ =
      ∫ x, Wick.product w x * ⟪ξ, Tube.ket P (wickRotate x)⟫_ℂ := by
  let F (x : Config 2 n) := Wick.product w x • Tube.test (wickRotate x)
  have hc : Continuous F := by
    apply continuous_of_tsupport
    intro x hx
    have ho : Magnetic.Ordered x := ordered_support w
      (tsupport_smul_subset_left (⇑(Wick.product w)) (fun y => Tube.test (wickRotate y)) hx)
    have ht := Tube.test_continuous.continuousAt
      ((Tube.isOpen_inside n).mem_nhds (Path.wick_inside ho))
    exact (Wick.product w).continuous.continuousAt.smul (ht.comp continuous_wick.continuousAt)
  have hs : HasCompactSupport F := (Wick.product_support w).1.smul_right
  obtain ⟨φ, hφ⟩ := exists_integral hc hs
  have hfreq (p : Config 2 n) :
      Wick.physics φ p = ∫ x, Wick.physics (F x) p :=
    hφ (((BoundedContinuousFunction.evalCLM ℂ p).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Config 2 n) ℂ)).comp Wick.physics)
  obtain ⟨ψ, hψ⟩ := Wick.matches_exists (Wick.orderedSource w)
  have hv : P.joint n φ = P.word w := by
    rw [Wick.Pair.word, ← P.joint_eq_ket hψ]
    apply UniqueCFT.Modular.Bisognano.joint_congr P
    intro p hp
    rw [← physics_value, ← physics_value, hfreq, matched_frequency hψ p hp]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, map_smul, smul_apply, smul_eq_mul]
    by_cases hx : Wick.product w x = 0
    · simp only [hx, zero_mul]
    have ho := ordered_support w (subset_tsupport _ hx)
    rw [physics_value, Tube.fourier (Path.wick_inside ho) p hp]
  have hξ : ⟪ξ, P.joint n φ⟫_ℂ = ∫ x, ⟪ξ, P.joint n (F x)⟫_ℂ :=
    hφ ((innerSL ℂ ξ).comp (P.joint n))
  rw [← hv, hξ]
  simp only [F, map_smul, inner_smul_right, Tube.ket]

/-- The identification uses the same magnetic Hilbert space and
normalization at all arities. -/
theorem ket_eq {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    {n : ℕ} {X : Config 2 n} (hX : Magnetic.Ordered X) :
    Tube.ket (Wick.actualPair h.2.1.reconstruction) (wickRotate X) = Magnetic.vector h X := by
  let P := Wick.actualPair h.2.1.reconstruction
  obtain ⟨w, hw⟩ := hX.exists_narrowing
  apply ext_inner_left ℂ
  intro ξ
  have hc (x : Config 2 n) (hx : Magnetic.Ordered x) :
      ContinuousAt (fun y => ⟪ξ, Tube.ket P (wickRotate y)⟫_ℂ) x :=
    continuousAt_const.inner (((Tube.continuous P).continuousAt
      ((Tube.isOpen_inside n).mem_nhds (Path.wick_inside hx))).comp continuous_wick.continuousAt)
  exact tendsto_nhds_unique ((tendsto_product hX hw hc).congr fun k => (smear P (w k) ξ).symm)
    ((tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ) (Magnetic.tendsto_vector h hX hw))

end StressTensor.IsingIII.QuarterTurn.Word
end
