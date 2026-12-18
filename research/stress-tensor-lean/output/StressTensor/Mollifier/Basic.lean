module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import NonzeroQFT.HankelBump
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth approximation of compact tensor tests. The normalization
and support hypotheses on the kernel do not require radial symmetry. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric ContinuousLinearMap
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology ContDiff Convolution Pointwise

variable {φ : RealTest} {δ : ℝ} {f : Point 2 → ℝ} {H : Point 2 → Tensor}
    {K : Set (Point 2)}

def smooth (φ : RealTest) (f : Point 2 → ℝ) : Point 2 → ℝ :=
  (φ : Point 2 → ℝ) ⋆[lsmul ℝ ℝ, volume] f

def smear (φ : RealTest) (H : Point 2 → Tensor) (x : Point 2) : Tensor :=
  Matrix.of fun i j => smooth φ (fun y => H y i j) x

/-- The translated tensor observation at a single integration point. -/
def window (φ : RealTest) (H : Point 2 → Tensor) (t x : Point 2) : Tensor :=
  φ (x - t) • H t

/-- Linearity only on smooth compactly supported symmetric tests. -/
def Linear (L : (Point 2 → Tensor) → ℝ) : Prop :=
  ∀ H G : Point 2 → Tensor, IsTensorTest H → IsTensorTest G → ∀ c : ℝ,
    L (fun x => H x - c • G x) = L H - c * L G

/-- A finite-order bound on a common support set. -/
def Order (L : (Point 2 → Tensor) → ℝ) (K : Set (Point 2)) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Point 2 → Tensor, IsTensorTest H → tsupport H ⊆ K →
    ∀ b : ℝ, 0 ≤ b → (∀ (i j : Fin 3) (n : ℕ), n ≤ N → ∀ x : Point 2,
      ‖iteratedFDeriv ℝ n (fun y => H y i j) x‖ ≤ b) → |L H| ≤ C * b

theorem smooth_eq (φ : RealTest) (f : Point 2 → ℝ) (x : Point 2) :
    smooth φ f x = ∫ t, φ t * f (x - t) := rfl

theorem smooth_swap (φ : RealTest) (f : Point 2 → ℝ) (x : Point 2) :
    smooth φ f x = ∫ t, φ (x - t) * f t := by
  rw [smooth,convolution_eq_swap]
  rfl

theorem smooth_diff (φ : RealTest) (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smooth φ f) :=
  hc.contDiff_convolution_right (lsmul ℝ ℝ) φ.continuous.locallyIntegrable hd

theorem smooth_support (hφ : IsUnitBumpAt φ 0 δ) (hc : HasCompactSupport f) :
    tsupport (smooth φ f) ⊆ tsupport f + closedBall 0 δ :=
  closure_minimal ((support_convolution_subset_swap (lsmul ℝ ℝ)).trans
    (Set.add_subset_add subset_closure hφ.support))
    (hc.isCompact.add (isCompact_closedBall _ _)).isClosed

theorem entry_compact (hc : HasCompactSupport H) (i j : Fin 3) :
    HasCompactSupport (fun x => H x i j) :=
  hc.mono fun _ hx he => hx (congrArg (fun A : Tensor => A i j) he)

theorem entry_support (H : Point 2 → Tensor) (i j : Fin 3) :
    tsupport (fun x => H x i j) ⊆ tsupport H :=
  closure_mono fun _ hx he => hx (congrArg (fun A : Tensor => A i j) he)

theorem smear_support (hφ : IsUnitBumpAt φ 0 δ) (hc : HasCompactSupport H) :
    tsupport (smear φ H) ⊆ tsupport H + closedBall 0 δ := by
  refine closure_minimal ?_ (hc.isCompact.add (isCompact_closedBall _ _)).isClosed
  intro x hx
  by_contra he
  apply hx
  ext i j
  apply image_eq_zero_of_notMem_tsupport (f := smooth φ (fun y => H y i j))
  exact fun h => he (Set.add_subset_add (entry_support H i j) Set.Subset.rfl
    (smooth_support hφ (entry_compact hc i j) h))

theorem smear_test (hφ : IsUnitBumpAt φ 0 δ) (hH : IsTensorTest H) :
    IsTensorTest (smear φ H) := by
  refine ⟨(hH.1.isCompact.add (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) (smear_support hφ hH.1),fun x => ?_,
    fun i j => smooth_diff φ (entry_compact hH.1 i j) (hH.2.2 i j)⟩
  ext i j
  change smooth φ (fun y => H y j i) x = smooth φ (fun y => H y i j) x
  rw [show (fun y => H y j i) = (fun y => H y i j) from funext fun y => (hH.2.1 y).apply i j]

theorem window_support (hφ : IsUnitBumpAt φ 0 δ) (hc : HasCompactSupport H) (t : Point 2) :
    tsupport (window φ H t) ⊆ tsupport H + closedBall 0 δ := by
  refine closure_minimal ?_ (hc.isCompact.add (isCompact_closedBall _ _)).isClosed
  intro x hx
  have ht : H t ≠ 0 := fun he => hx (by rw [window,he,smul_zero])
  have hu : φ (x-t) ≠ 0 := fun he => hx (by rw [window,he,zero_smul])
  exact Set.mem_add.mpr ⟨t,subset_tsupport H ht,x-t,hφ.support hu,add_sub_cancel _ _⟩

theorem window_test (hφ : IsUnitBumpAt φ 0 δ) (hH : IsTensorTest H) (t : Point 2) :
    IsTensorTest (window φ H t) := by
  refine ⟨(hH.1.isCompact.add (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) (window_support hφ hH.1 t),fun _ => (hH.2.1 t).smul _,?_⟩
  exact fun _ _ => ((φ.smooth ⊤).comp (contDiff_id.sub contDiff_const)).mul contDiff_const

end StressTensor.Mollifier
end
