module

public import UniqueCFT.Field.TwoPointGeometry
import UniqueCFT.Conformal.Radial.Strong
import Mathlib.Tactic.FunProp

/-! Approximation on the Euclidean unit sphere by directions with
nonzero time component. The ambient coordinate norm need not be radial. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

/-- Perturbations in the time coordinate followed by radial normalization suffice
even at a direction in the equal-time plane. -/
theorem exists_approach (e : Point 2) (he : radius e = 1) :
    ∃ u : ℕ → Point 2, (∀ i, radius (u i) = 1 ∧ u i 0 ≠ 0) ∧ Tendsto u atTop (𝓝 e) := by
  by_cases h : e 0 = 0
  · obtain ⟨a,_,ha,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    let v (i : ℕ) := e + a i • (Pi.single 0 1 : Point 2)
    have hv (i : ℕ) : v i 0 ≠ 0 := by
      simpa only [v, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, h, zero_add] using (ha i).ne'
    have hr (i : ℕ) : 0 < radius (v i) :=
      UniqueCFT.radius_pos_of_ne _ fun hz => hv i (congrFun hz 0)
    refine ⟨fun i => (radius (v i))⁻¹ • v i, fun i => ⟨?_,?_⟩, ?_⟩
    · rw [UniqueCFT.Radial.radius_scale (inv_pos.mpr (hr i)), inv_mul_cancel₀ (hr i).ne']
    · exact mul_ne_zero (inv_ne_zero (hr i).ne') (hv i)
    have hlim : Tendsto v atTop (𝓝 e) := by
      simpa only [zero_smul, add_zero] using (ht.smul_const (Pi.single 0 1 : Point 2)).const_add e
    have hc : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
    have hrad : Tendsto (fun i => radius (v i)) atTop (𝓝 1) := he ▸ (hc.tendsto e).comp hlim
    simpa only [inv_one, one_smul] using (hrad.inv₀ one_ne_zero).smul hlim
  exact ⟨fun _ => e, fun _ => ⟨he,h⟩, tendsto_const_nhds⟩

/-- Equality on unequal-time directions extends to the whole unit sphere
by relative continuity, with no assumption away from the sphere. -/
theorem eq_on_sphere {E : Type*} [TopologicalSpace E] [T2Space E] {F G : Point 2 → E}
    (hF : ContinuousOn F {e | radius e = 1}) (hG : ContinuousOn G {e | radius e = 1})
    (heq : ∀ e, radius e = 1 → e 0 ≠ 0 → F e = G e) (e : Point 2) (he : radius e = 1) :
    F e = G e := by
  obtain ⟨u,hu,ht⟩ := exists_approach e he
  have hs : Tendsto u atTop (𝓝[{e | radius e = 1}] e) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => (hu i).1⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hF e he).tendsto.comp hs)
    ((hG e he).tendsto.comp hs) (Eventually.of_forall fun i => heq _ (hu i).1 (hu i).2)

end StressTensor.IsingIII.OPE.Buffered
