module

public import UniqueCFT.Lattice.Strip.Window.Interior.TraceJoint
public import UniqueCFT.Lattice.Strip.Window.Interior.SingleTrace

/-! The two-copy scalar tests are evaluated using single-copy strong
limits. The linear term pairs the two local vacuum insertions on the
same sample. The reference term uses the two marginal samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Kosaki Matrix Filter MeasureTheory QFTModel.Ising3D ContinuousLinearMap
open scoped Topology RealInnerProductSpace Matrix Kronecker

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S T V : ℕ → Finset PlaneSite} (h : ∀ n, Disjoint (S n) (T n))
    (hs : ∀ n, S n ⊆ V n) (ht : ∀ n, T n ⊆ V n) (hV : Germ.Exhausts a V)
    {X X' : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {Y Y' : ∀ n, Matrix (Pattern (T n)) (Pattern (T n)) ℝ}
    {x x' y y' : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem tendsto_joint (hx : Single.Approximates r hs hV X x)
    (hy : Single.Approximates r ht hV Y y) :
    Tendsto (fun n => (Mutual.finiteJoint (planeLaw ν) (V n) (h n) * (X n ⊗ₖ Y n)).trace)
      atTop (𝓝 ⟪Single.one μ, x (y (Single.one μ))⟫) := by
  have ha := Single.vacuum_limit r hs hV hx.transpose
  have hb := Single.vacuum_limit r ht hV hy
  have hh := ha.inner (𝕜 := ℝ) hb
  rw [(Single.embed μ).inner_map_map, adjoint_inner_left] at hh
  refine hh.congr fun n => ?_
  rw [observe_inner, trace_joint ν (h n) (hs n) (ht n)]

theorem tendsto_domain (hx : Single.Approximates r hs hV X x)
    (hy : Single.Approximates r ht hV Y y)
    (hx' : Single.Approximates r hs hV X' x') (hy' : Single.Approximates r ht hV Y' y')
    (hc : Commute x y) (hc' : Commute x' (adjoint y)) :
    Tendsto (fun n => domainPair (Mutual.finiteJoint (planeLaw ν) (V n) (h n))
      (X' n ⊗ₖ Y' n) (X n ⊗ₖ Y n)) atTop
      (𝓝 ⟪x (y (Single.one μ)), x' (y' (Single.one μ))⟫) := by
  have hh := tendsto_joint r h hs ht hV (hx.transpose.comp hx') (hy.transpose.comp hy')
  have hc₀ (u) : x (y u) = y (x u) := DFunLike.congr_fun hc.eq u
  have hc₁ (u) : x' (adjoint y u) = adjoint y (x' u) := DFunLike.congr_fun hc'.eq u
  simp only [ContinuousLinearMap.comp_apply, adjoint_inner_right, hc₁] at hh
  rw [hc₀]
  simpa only [domainPair, ← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul] using hh

theorem tendsto_range (hx : Single.Approximates r hs hV X x)
    (hy : Single.Approximates r ht hV Y y)
    (hx' : Single.Approximates r hs hV X' x') (hy' : Single.Approximates r ht hV Y' y') :
    Tendsto (fun n => rangePair (Mutual.product (Mutual.finiteJoint (planeLaw ν) (V n) (h n)))
      (X n ⊗ₖ Y n) (X' n ⊗ₖ Y' n)) atTop
      (𝓝 (⟪adjoint x (Single.one μ), adjoint x' (Single.one μ)⟫ *
        ⟪adjoint y (Single.one μ), adjoint y' (Single.one μ)⟫)) := by
  have hh := (tendsto_single r hs hV (hx.comp hx'.transpose)).mul
    (tendsto_single r ht hV (hy.comp hy'.transpose))
  simp only [adjoint_inner_left]
  refine hh.congr fun n => ?_
  rw [rangePair, Mutual.product_finiteJoint _ _ (h n) (Finset.union_subset (hs n) (ht n)),
    ← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]

end UniqueCFT.StripWindow.Interior
end
