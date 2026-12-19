module

public import StressTensor.IsingIII.QuarterTurn.Basic

/-! Window identities at real and imaginary rapidity, and the
corresponding symmetry of the unbounded spectral graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.Modular (standard lift)
open UniqueCFT.Modular.Inclusion (smooth)
open UniqueCFT.Modular.Logarithm (smooth_lift windowMap windowPower windowPower_eq)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A purely imaginary boost parameter makes every bounded spectral
multiplier real, regardless of the sign of the angular frequency. -/
theorem window_selfAdjoint (S : StandardSubspace H) (n : ℕ) (α : ℝ) :
    IsSelfAdjoint (smooth S n ((α : ℂ) * Complex.I)) := by
  let z := (α : ℂ) * Complex.I
  have hw : star (windowMap n z) = windowMap n z := by
    ext1 s
    change star (windowPower n z s.val) = windowPower n z s.val
    rw [windowPower_eq, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [z, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
  have he : smooth S n z = lift S (windowMap n z) :=
    ContinuousLinearMap.ext fun x => smooth_lift S x n z
  change star (smooth S n z) = smooth S n z
  rw [he, ← map_star, hw]

variable {R : WightmanFamily 2} {α : ℝ} {ξ η u v : GNS.space R}

theorem Graph.inner (h : Graph R α ξ η) (k : Graph R α u v) :
    ⟪η, u⟫_ℂ = ⟪ξ, v⟫_ℂ := by
  obtain ⟨hs, he⟩ := h
  refine tendsto_nhds_unique (he.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))) ?_
  refine ((tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ) (k.tendsto hs)).congr fun n => ?_
  have ha := (window_selfAdjoint (standard hs.1 hs.2) n α).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at ha
  exact ((ContinuousLinearMap.adjoint_inner_left _ u ξ).symm.trans
    (congrArg (fun A : GNS.space R →L[ℂ] GNS.space R => ⟪A ξ, u⟫_ℂ) ha))

omit [CompleteSpace H] in
/-- The quarter turn transfers from one leg of a pairing to the other. -/
theorem pairing (U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (V : H ≃ₗᵢ[ℂ] GNS.space R)
    {a w : H} {b ξ : GNS.space R} (ha : E R (V a) (U b)) (hw : E R (U ξ) (V w)) :
    ⟪a, w⟫_ℂ = ⟪b, ξ⟫_ℂ := by
  simpa only [LinearIsometryEquiv.inner_map_map] using (Graph.inner ha hw).symm

end StressTensor.IsingIII.QuarterTurn
end
