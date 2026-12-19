module

public import StressTensor.IsingIII.QuarterTurn.Tube.Basic

/-! The point vector is strongly continuous and all its scalar pairings
are holomorphic. The frequency representative equals the uncut plane
wave exactly on the full joint spectral support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Tube

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Modular
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (WightmanFamily)
open OSReconstruction
open scoped InnerProductSpace Topology

variable {n : ℕ} {A : Wick.Euclidean 2} {R : WightmanFamily 2}
    {Z : Fin n → Fin 3 → ℂ}

private theorem cone (n : ℕ) : IsCone (ForwardConeFlat 2 n) :=
  fun y hy t ht => forwardConeFlat_isCone 2 n t ht y hy

theorem isOpen_inside (n : ℕ) : IsOpen {Z : Fin n → Fin 3 → ℂ | Inside Z} :=
  (SCV.tubeDomain_isOpen (forwardConeFlat_isOpen 2 n)).preimage
    (flattenCLEquiv n 3).continuous

/-- On the actual joint spectrum the cutoff is identically one. The
physics Fourier normalization has no additional factor of two pi. -/
theorem fourier (hZ : Inside Z) (p : Config 2 n)
    (hp : ∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) :
    (∫ x, test Z x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ∑ i, ∑ j, (p i j : ℂ) * Z i j) := by
  obtain ⟨q, rfl⟩ := (flattenCLEquivReal n (2 + 1)).symm.surjective p
  rw [← GNS.physicsFourier_integral _ q, test, Bisognano.physicalTest_fourier]
  refine (multiDimPsiZExt_apply_of_mem_dualCone (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n) (cone n)
    (rToEForwardConeFlat_salient n) (flattenCLEquiv n 3 Z) hZ
    (GNS.dual_of_tailMomentum hp)).trans ?_
  apply congrArg Complex.exp
  apply congrArg (Complex.I * ·)
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [flattenCLEquiv_apply, flattenCLEquivReal_symm_apply, Equiv.symm_apply_apply, mul_comm]

/-- Continuity before pairing with the GNS map allows smearing over
arbitrary compact sets of ordered configurations. -/
theorem test_continuous : ContinuousOn (test (n := n)) {Z | Inside Z} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := continuous_multiDimPsiZExt_comp_of_mem_tube (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    (cone n)
    (rToEForwardConeFlat_salient n)
    (fun z : {Z : Fin n → Fin 3 → ℂ | Inside Z} => flattenCLEquiv n 3 z.val)
    ((flattenCLEquiv n 3).continuous.comp continuous_subtypeVal)
    (fun z => z.property)
  exact (Bisognano.physicalTest n).continuous.comp hc

theorem continuous (P : Wick.Pair A R) :
    ContinuousOn (fun Z : Fin n → Fin 3 → ℂ => ket P Z) {Z | Inside Z} :=
  (P.joint n).continuous.comp_continuousOn test_continuous

/-- Scalar pairings are the canonical Fourier–Laplace extensions of the
joint vacuum distribution, so they are holomorphic in all insertions. -/
theorem holomorphic (P : Wick.Pair A R) (u : GNS.space R) :
    DifferentiableOn ℂ (fun Z : Fin n → Fin 3 → ℂ => ⟪u, ket P Z⟫_ℂ) {Z | Inside Z} := by
  have h := fourierLaplaceExtMultiDim_holomorphic (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    (cone n)
    (rToEForwardConeFlat_salient n)
    (P.jointFrequency n u) (P.jointFrequency_support n u)
  have hm : Set.MapsTo (flattenCLEquiv n 3) {Z | Inside Z}
      (SCV.TubeDomain (ForwardConeFlat 2 n)) := fun _ hz => hz
  refine (h.comp (flattenCLEquiv n 3).differentiable.differentiableOn hm).congr ?_
  intro z _
  exact (fourierLaplaceExtMultiDim_eq_ext (ForwardConeFlat 2 n)
    (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n) (cone n)
    (rToEForwardConeFlat_salient n) (P.jointFrequency n u) (flattenCLEquiv n 3 z)).symm

end StressTensor.IsingIII.QuarterTurn.Tube
end
