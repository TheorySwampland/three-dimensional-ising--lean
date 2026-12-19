module

public import StressTensor.IsingIII.RealTime.Schur.Approximation

/-! Commutation of closed symmetric graphs affiliated with opposite
algebras. A single sequence of bounded approximants preserves the
second graph. Closedness gives the reversed product on every vector
where the first product and both individual operators are defined. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Local

open Filter Schur UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G F : Submodule ℂ (Double.Space E)} {M : VonNeumannAlgebra E}
    {x y gx gy fx fy z w : E}

theorem unique (hg : SymmetricGraph G)
    (hz : Double.pair x z ∈ G) (hw : Double.pair x w ∈ G) : z = w :=
  tendsto_nhds_unique (hg.approx_limit hz) (hg.approx_limit hw)

theorem approx_pair (hg : SymmetricGraph G)
    (hG : SymmetricGraph.Affiliated G M) (hF : SymmetricGraph.Affiliated F M.commutant)
    (hy : Double.pair y fy ∈ F) (n : ℕ) :
    Double.pair (hg.approx n y) (hg.approx n fy) ∈ F := by
  have hm : hg.approx n ∈ M.commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hg.approx_mem hG n
  have he := hF (hg.approx n) hm (Double.pair y fy) hy
  rw [Double.diag_apply] at he
  exact he

/-- Weak commutation on the entire intersection of the two domains. -/
theorem weak (hg : SymmetricGraph G) (hf : SymmetricGraph F)
    (hG : SymmetricGraph.Affiliated G M) (hF : SymmetricGraph.Affiliated F M.commutant)
    (hgx : Double.pair x gx ∈ G) (hfx : Double.pair x fx ∈ F)
    (hgy : Double.pair y gy ∈ G) (hfy : Double.pair y fy ∈ F) :
    ⟪gx, fy⟫_ℂ = ⟪fx, gy⟫_ℂ := by
  have h₁ := (hg.approx_limit hgx).inner (𝕜 := ℂ) (tendsto_const_nhds (x := fy))
  have h₂ := (tendsto_const_nhds (x := fx)).inner (𝕜 := ℂ) (hg.approx_limit hgy)
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (hg.approx_selfAdjoint n).star_eq]
  exact (hf.symmetric hfx (approx_pair hg hG hF hfy n)).symm

/-- Existence of the reversed product follows by closing the second graph. -/
theorem exchange (hg : SymmetricGraph G) (hf : SymmetricGraph F)
    (hG : SymmetricGraph.Affiliated G M) (hF : SymmetricGraph.Affiliated F M.commutant)
    (hgy : Double.pair y gy ∈ G) (hfy : Double.pair y fy ∈ F)
    (hz : Double.pair fy z ∈ G) : Double.pair gy z ∈ F :=
  (hf.closed.preimage (WithLp.prod_continuous_toLp 2 E E)).mem_of_tendsto
    ((hg.approx_limit hgy).prodMk_nhds (hg.approx_limit hz))
    (Eventually.of_forall (approx_pair hg hG hF hfy))

theorem commute (hg : SymmetricGraph G) (hf : SymmetricGraph F)
    (hG : SymmetricGraph.Affiliated G M) (hF : SymmetricGraph.Affiliated F M.commutant)
    (hgy : Double.pair y gy ∈ G) (hfy : Double.pair y fy ∈ F)
    (hz : Double.pair fy z ∈ G) (hw : Double.pair gy w ∈ F) : z = w :=
  unique hf (exchange hg hf hG hF hgy hfy hz) hw

end StressTensor.IsingIII.RealTime.Local
end
