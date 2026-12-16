module

public import UniqueCFT.Lattice.Strip.Window.Single.Insertion
public import UniqueCFT.Lattice.Strip.Window.Interior.TensorNorm

/-! Strong action on a single copy evaluates the marginal trace.
No change of reference measure is needed here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Kosaki Filter MeasureTheory QFTModel.Ising3D
open scoped Topology RealInnerProductSpace Matrix

theorem trace_single {S V : Finset PlaneSite} (ν : CriticalState) (hs : S ⊆ V)
    (X : Matrix (Pattern S) (Pattern S) ℝ) :
    (reduction (planeLaw ν) S (V \ S) * X).trace =
      ⟪Single.vacuum ν hs, Fiber.actExterior (Pattern (V \ S)) X (Single.vacuum ν hs)⟫ := by
  let v := Single.vacuum ν hs
  let a := fun (w : Pattern (V \ S)) (i : Pattern S) => v i w
  have he : reduction (planeLaw ν) S (V \ S) = Fiber.density a := by
    ext i j
    rw [reduction_apply, Fiber.density_apply]
    simp only [a, v, Single.vacuum_pair, Transfer.pair]
  rw [he, Fiber.trace_density_mul]
  exact (Fiber.exchange (Pattern S) (Pattern (V \ S))).inner_map_map v
    (Fiber.actExterior (Pattern (V \ S)) X v)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem tendsto_single (h : Single.Approximates r hs hV X x) :
    Tendsto (fun n => (reduction (planeLaw ν) (S n) (V n \ S n) * X n).trace)
      atTop (𝓝 ⟪Single.one μ, x (Single.one μ)⟫) := by
  let C := Single.coupling r hs hV
  have hv := Single.strong_vacuum r hs hV
  have hu := h.strong.act _ _ hv
  have he := StrongApproximation.pair C.contractive C.asymptotic_inner _ _ _ _ hv hu
  exact he.congr fun n => (trace_single ν (hs n) (X n)).symm

theorem observe_inner (n : ℕ) (A : Finset PlaneSite) (f g : Pattern A → ℝ) :
    ⟪Single.observe r n A f, Single.observe r n A g⟫ =
      ∑ z, Entropy.weight (planeLaw ν) z * (f z * g z) := by
  rw [L2.inner_def]
  have hm := (Single.draw ν (Likelihood.sample_law r n) A).integral (fun z _ => f z * g z)
  simp only [Single.row, Single.col, one_mul, Fintype.sum_unique] at hm
  refine Eq.trans (integral_congr_ae ?_) hm
  filter_upwards [Single.observe_ae r n A f, Single.observe_ae r n A g] with ω hf hg
  rw [Real.inner_apply, hf, hg]
  rfl

end UniqueCFT.StripWindow.Interior
end
