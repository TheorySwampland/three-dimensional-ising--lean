module

public import UniqueCFT.Field.Spectrum.Minkowski
public import UniqueCFT.Conformal.Spectrum.Boost
import IsingI.Cluster

/-! Boost covariance of the joint Wightman test vector by density
of tensors of real Schwartz functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Boost

open MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped InnerProductSpace Topology

variable {n : ℕ} {A : Wick.Euclidean 2} {R : WightmanFamily 2}

/-- Simultaneous real boost of all arguments of an n-point function. -/
def lift (n : ℕ) (t : ℝ) : Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ => Diamond.boostEquiv 0 t

theorem lift_apply (t : ℝ) (x : Config 2 n) (i : Fin n) :
    lift n t x i = Diamond.boostEquiv 0 t (x i) := rfl

/-- A spacetime boost acts on the joint test by precomposition with its
inverse, just as on each real letter of a word. -/
theorem joint (P : Wick.Pair A R) (t : ℝ) (φ : Test 2 n) :
    boostUnitary R 0 t (P.joint n φ) =
      P.joint n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lift n t).symm φ) := by
  let U := (boostUnitary R 0 t).toLinearIsometry.toContinuousLinearMap.comp (P.joint n)
  let V := (P.joint n).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lift n t).symm)
  have he : U = V := by
    apply ContinuousLinearMap.ext
    intro g
    refine (isClosed_eq U.continuous V.continuous).closure_subset_iff.mpr
      ?_ (IsingI.schwartzTensorDensity n g)
    intro ψ hψ
    change U ψ = V ψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨f, hf⟩ := hψ
      change boostUnitary R 0 t (P.joint n ψ) =
        P.joint n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lift n t).symm ψ)
      rw [P.joint_ofFn f ψ hf, boostUnitary_vector, List.map_ofFn]
      exact (P.joint_ofFn (Diamond.boostTest 0 t ∘ f) _ (fun x => by
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hf]
        rfl)).symm
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  exact DFunLike.congr_fun he φ

end StressTensor.IsingIII.QuarterTurn.Boost
end
