module

public import StressTensor.Ward.Balance
public import StressTensor.Ward.Quadratic.Tail
public import StressTensor.Primary.Rotation.Main
public import StressTensor.Affine.Translation.Rigid
import Mathlib.Tactic.Linarith

/-! The same physical region can be used for every summand in the
velocity decomposition. It can be enlarged before either limit, with
a margin for both the velocity and the magnetic tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open QFTInfra.WightmanAxiom QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Contact (TestBound test_bound physicalBox)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {m : ℕ} {f : Fin m → RealTest} {v : Fin 3 → RealTest}
    {H : Point 2 → Tensor} {Δ R M r : ℝ}

theorem enlarge (h : TestBound H f r M) (hr : r ≤ R) : TestBound H f R M where
  radius := h.radius.trans hr
  constant := h.constant
  tensor := h.tensor
  magnetic := h.magnetic
  variation := h.variation
  tensor_zero x hx := h.tensor_zero x (hr.trans_lt hx)
  magnetic_zero i x hx := h.magnetic_zero i x (hr.trans_lt hx)

theorem test_box (hf : IsCompactFamily f) (hv : IsCompactFamily v) :
    ∃ r M, ∀ R, r ≤ R → 16 ≤ R ∧ TestBound (project (strain v)) f R M ∧ Supported (2*R) v := by
  obtain ⟨L, M, hw⟩ := test_bound (project_test (strain_test hv)) hf
  have hc : IsCompact (⋃ d, tsupport (v d : Point 2 → ℝ)) := isCompact_iUnion fun d => hv d
  obtain ⟨P, hp⟩ := hc.isBounded.exists_norm_le
  refine ⟨max 16 (max L (8*P)), M, fun R hr => ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨hR, hL, hP⟩ := hr
  refine ⟨hR, enlarge hw hL, fun d x hx => ?_⟩
  exact (hp x (Set.mem_iUnion.mpr ⟨d, hx⟩)).trans (by linarith)

theorem covers (hw : TestBound H f R M) (a : ℝ) (ha : 0 < a) :
    Covers (physicalBox (2*R) a) a f := by
  have hR : R ≤ 2 * R := by linarith [hw.radius]
  exact fun i x hx => (enlarge hw hR).magnetic_off ha i x hx

theorem assemble (h : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hq : Vanishes (grid ν z f R (fun a => quadratic a Δ v)))
    (ht : Vanishes (grid ν z f R (fun a => remainder a Δ v))) :
    Cancellation ν z Δ R f v :=
  ⟨Primary.Rotation.skew_vanishes h hR f v,
    Primary.Rotation.dilation_vanishes h hR f v, Affine.Translation.rigid_vanishes h hR f v,
    hq, ht⟩

end StressTensor.Ward.Quadratic
end
