module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Test
public import UniqueCFT.Conformal.Diamond.DilationAction
public import UniqueCFT.Field.Spectrum.Minkowski
import IsingI.Cluster

/-! The unitary dilation acts on every homogeneous Schwartz vector
by transporting its density and multiplying once per magnetic letter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped SchwartzMap

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ r : ℝ} {n : ℕ}

/-- Dilation on joint tests follows from the dilation on real words
by continuity and density of finite linear combinations of tensors. -/
theorem dilation_joint (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    {E : Wick.Euclidean 2} (P : Wick.Pair E R) (hr : 0 < r) (φ : Test 2 n) :
    Diamond.dilationUnitary hR hs r (P.joint n φ) =
      ((r^Δ)^n) • P.joint n (jointPush n hr φ) := by
  let A := ((Diamond.scaleGroup hR hs).U (Real.log r)).comp (P.joint n)
  let B := (↑((r^Δ)^n) : ℂ) • (P.joint n).comp (jointPush n hr)
  rw [← Complex.coe_smul]
  change A φ = B φ
  refine (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr
    ?_ (IsingI.schwartzTensorDensity n φ)
  intro ψ hψ
  change A ψ = B ψ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨f,hf⟩ := hψ
    change (Diamond.scaleGroup hR hs).U (Real.log r) (P.joint n ψ) =
      (↑((r^Δ)^n) : ℂ) • P.joint n (jointPush n hr ψ)
    rw [P.joint_ofFn f ψ hf, Diamond.scaleGroup_vector, List.map_ofFn, ← map_smul]
    refine (P.joint_ofFn (Diamond.scaleTest Δ (Real.log r) ∘ f) _ ?_).symm
    intro x
    simp only [smul_apply, smul_eq_mul, jointPush_apply,
      Function.comp_apply, Diamond.scaleTest, Real.exp_log hr, ← Real.rpow_def_of_pos hr,
      Diamond.pushScale_apply hr, Finset.prod_mul_distrib, Fin.prod_const, Complex.ofReal_mul]
    exact congrArg (fun c : ℂ => (↑((r^Δ)^n) : ℂ) * ((↑(((r^3)⁻¹)^n) : ℂ) * c))
      (hf (r⁻¹ • x))
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
