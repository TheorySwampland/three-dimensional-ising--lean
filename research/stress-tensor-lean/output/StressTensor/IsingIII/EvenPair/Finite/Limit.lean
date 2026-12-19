module

public import StressTensor.IsingIII.EvenPair.Finite.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-! A finite-dimensional family is closed in the topology of pointwise
convergence at positive times. The resulting parameters work at all those
times, even when a chosen sequence of coefficients has no limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

/-- Restrict to positive times before closing the range in the product topology. -/
theorem closed_range {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E]
    (A : K →ₗ[ℝ] (ℝ → E)) (v : ℝ → E) (b : ℕ → K)
    (ht : ∀ t, 0 < t → Tendsto (fun n => A (b n) t) atTop (𝓝 (v t))) :
    ∃ c : K, ∀ t, 0 < t → A c t = v t := by
  let L : K →ₗ[ℝ] (Set.Ioi (0 : ℝ) → E) := {
    toFun := fun k t => A k t
    map_add' := by intro x y; funext t; rw [map_add]; rfl
    map_smul' := by intro r x; funext t; rw [map_smul]; rfl }
  have hl : Tendsto (fun n => L (b n)) atTop (𝓝 (fun t : Set.Ioi (0 : ℝ) => v t)) :=
    tendsto_pi_nhds.mpr fun t => ht t t.property
  have hm := L.range.isClosed_of_finiteDimensional.mem_of_tendsto hl
    (Eventually.of_forall fun n => LinearMap.mem_range.mpr ⟨b n,rfl⟩)
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp hm
  exact ⟨c, fun t h => congrFun hc ⟨t,h⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One coefficient for the pair, two single-end parameters and one
vacuum coefficient suffice simultaneously for every positive time. -/
theorem coefficients (V Y : ℝ → E) (S T : K →ₗ[ℝ] (ℝ → E)) (u : E)
    (a : ℕ → ℂ) (b c : ℕ → K) (d : ℕ → ℂ)
    (ht : ∀ t, 0 < t → Tendsto
      (fun n => a n • Y t + S (b n) t + T (c n) t + d n • u) atTop (𝓝 (V t))) :
    ∃ (a : ℂ) (b c : K) (d : ℂ), ∀ t, 0 < t →
      V t = a • Y t + S b t + T c t + d • u := by
  let A : (ℂ × K × K × ℂ) →ₗ[ℝ] (ℝ → E) := {
    toFun := fun q t => q.1 • Y t + S q.2.1 t + T q.2.2.1 t + q.2.2.2 • u
    map_add' := by
      intro x y
      funext t
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, map_add]
      abel
    map_smul' := by
      intro r x
      funext t
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply,
        smul_add, smul_assoc] }
  obtain ⟨q,hq⟩ := closed_range A V (fun n => (a n, b n, c n, d n)) ht
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2, fun t h => (hq t h).symm⟩

#check @closed_range
#print axioms closed_range
#check @coefficients
#print axioms coefficients

end StressTensor.IsingIII.EvenPair.Finite
end
