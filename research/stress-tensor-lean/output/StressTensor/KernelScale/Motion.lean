module

public import StressTensor.KernelScale.Translate
public import StressTensor.KernelScale.Joint
public import StressTensor.Kernel.Lift
import UniqueCFT.Entropy.Transfer.Continuity
import Mathlib.Tactic.Linarith

/-! Strong convergence on a single coupling is stable under lattice
translation along any convergent physical offset. The approximating
spin readings need not be bounded uniformly or have fixed supports. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Mixing UniqueCFT.Transfer
open UniqueCFT.Entropy.Transfer (boundedSample_ae tendsto_of_sq_zero)
open StressTensor.Kernel (lift lift_ae)
open StressTensor.Mirror (reading reading_ae)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {k : ℕ}
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ} {x : Lp ℝ 2 μ.toMeasure}

private theorem cylinder_limit (r : Realization ν p a μ)
    (f : Fin k → RealTest) {G : (Fin k → ℝ) → ℝ} (hG : Continuous G)
    {C : ℝ} (hC : ∀ y, |G y| ≤ C) (hx : x =ᵐ[μ.toMeasure] cylinderTest f G)
    (hF : ∀ j, SpinLocal (S j)
      (fun σ => cylinderTest f G (normalizedMagnetization ν p (a j) σ))) :
    Tendsto (fun j => lift r j (reading ν (hF j))) atTop (𝓝 (bulkMap μ x)) := by
  let g := boundedCylinder f hG hC
  refine (r.sample_limit g hx).congr fun j => ?_
  exact Lp.ext ((boundedSample_ae (r.measurable_field j) g).trans
    (lift_ae r j (reading_ae ν (hF j))).symm)

private theorem cylinder_shift_limit (r : Realization ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 z))
    (f : Fin k → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C)
    (hx : x =ᵐ[μ.toMeasure] cylinderTest f G)
    (hF : ∀ j, SpinLocal (S j)
      (fun σ => cylinderTest f G (normalizedMagnetization ν p (a j) σ))) :
    Tendsto (fun j => lift r j (reading ν ((hF j).shift (o j)))) atTop
      (𝓝 (bulkMap μ (shiftLp r.limit z x))) := by
  let g (i : Fin k) := (f i).compSubConstCLM ℝ z
  have hg (i) : HasCompactSupport ⇑(g i) :=
    (hf i).comp_homeomorph (Homeomorph.subRight z)
  have hx' : shiftLp r.limit z x =ᵐ[μ.toMeasure] cylinderTest g G :=
    (Lp.coeFn_compMeasurePreserving x (shift_preserving r.limit z)).trans
      ((shift_preserving r.limit z).quasiMeasurePreserving.ae_eq_comp hx)
  choose T _ hT using fun j => cylinder_support ν p (r.limit.1.1 j) g
    (fun i => ⟨hg i, Set.subset_univ _⟩) G
  apply (cylinder_limit r g hG hC hx' hT).congr_dist
  refine tendsto_of_sq_zero ?_ (fun _ => dist_nonneg)
  refine (shifted_cylinder_error r.limit ho f hG hC).congr fun j => ?_
  rw [LinearIsometry.dist_map, dist_comm, reading_dist]
  rfl

/-- Transport strong convergence of arbitrary finite spin readings
along a sequence of lattice translations. -/
theorem shift_limit (r : Realization ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 z))
    (hF : ∀ j, SpinLocal (S j) (F j))
    (h : Tendsto (fun j => lift r j (reading ν (hF j))) atTop (𝓝 (bulkMap μ x))) :
    Tendsto (fun j => lift r j (reading ν ((hF j).shift (o j)))) atTop
      (𝓝 (bulkMap μ (shiftLp r.limit z x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,f,G,C,hf,hG,hC,v,hv,hd⟩ :=
    exists_cylinder_univ x (show 0 < ε / 4 by linarith)
  choose T _ hT using fun j => cylinder_support ν p (r.limit.1.1 j) f
    (fun i => ⟨hf i, Set.subset_univ _⟩) G
  have ht := cylinder_limit r f hG hC hv hT
  have hu := cylinder_shift_limit r ho f hf hG hC hv hT
  have hd' : dist (bulkMap μ x) (bulkMap μ v) < ε / 2 := by
    rw [LinearIsometry.dist_map]
    linarith
  filter_upwards [(h.dist ht).eventually_lt_const hd',
    Metric.tendsto_nhds.mp hu _ (show 0 < ε / 4 by linarith)] with j hj hj'
  refine (dist_triangle _ (lift r j (reading ν ((hT j).shift (o j)))) _).trans_lt ?_
  refine (add_le_add le_rfl (dist_triangle _ (bulkMap μ (shiftLp r.limit z v)) _)).trans_lt ?_
  rw [LinearIsometry.dist_map, shift_dist ν (o j) (hF j) (hT j), LinearIsometry.dist_map (bulkMap μ),
    LinearIsometry.dist_map, dist_comm v x]
  rw [LinearIsometry.dist_map] at hj
  linarith

end StressTensor.KernelScale
end
