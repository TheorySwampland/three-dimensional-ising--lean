module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Compact boundary values are automatically linear on compact tests.
Extend that restriction algebraically to use polynomial operations on
Schwartz tests, without assuming continuity or growth away from the edge. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

open UniqueCFT.Tube

private def compactSubspace (n : ℕ) : Submodule ℂ (Test 2 n) where
  carrier := {f | HasCompactSupport ⇑f}
  zero_mem' := by
    change HasCompactSupport (0 : Config 2 n → ℂ)
    simp [HasCompactSupport]
  add_mem' := by
    intro f g hf hg
    exact HasCompactSupport.add (f := ⇑f) (f' := ⇑g) hf hg
  smul_mem' := by
    intro c f hf
    exact HasCompactSupport.comp_left (f := ⇑f) hf (g := fun z => c • z) (smul_zero _)

variable {F : ComplexConfig 2 n → ℂ} {D : Test 2 n → ℂ}

/-- No values of the input functional on noncompact tests are used. -/
theorem linear_boundary (h : Boundary F D) :
    ∃ d : Test 2 n →ₗ[ℂ] ℂ, Boundary F d ∧
      ∀ f : Test 2 n, HasCompactSupport ⇑f → d f = D f := by
  obtain ⟨η,hη'⟩ := forwardConeAbs_nonempty 2 n
  have hη := (IsingI.forwardDirection_iff η).mpr hη'
  let S := compactSubspace n
  have hc (f : S) : HasCompactSupport ⇑f.val := f.property
  let d : S →ₗ[ℂ] ℂ := {
    toFun := fun f => D f.val
    map_add' := by
      intro f g
      have hfg := h.limit (f+g).val (hc (f+g)) η hη
      apply tendsto_nhds_unique hfg
      refine ((h.limit _ (hc f) η hη).add (h.limit _ (hc g) η hη)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← integral_add (IsingI.integrable_approach_compact h.holo hη hε (hc f))
        (IsingI.integrable_approach_compact h.holo hη hε (hc g))]
      apply integral_congr_ae
      filter_upwards with x
      exact (mul_add (F (approach x η ε)) (f.val x) (g.val x)).symm
    map_smul' := by
      intro c f
      have hcf := h.limit (c • f).val (hc (c • f)) η hη
      apply tendsto_nhds_unique hcf
      refine ((h.limit _ (hc f) η hη).const_mul c).congr fun ε => ?_
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      exact mul_left_comm c (F (approach x η ε)) (f.val x) }
  obtain ⟨d',he⟩ := d.exists_extend
  have heq (f : Test 2 n) (hf : HasCompactSupport ⇑f) : d' f = D f :=
    DFunLike.congr_fun he (⟨f,hf⟩ : S)
  refine ⟨d',⟨h.holo,fun f hf η hη => ?_⟩,heq⟩
  rw [heq f hf]
  exact h.limit f hf η hη

/-- The real infinitesimal action cannot enlarge a test's support. -/
theorem variation_compact {Δ : ℝ} {k : Fin 10} {f d : RealTest}
    (hf : HasCompactSupport ⇑f)
    (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f x -
      fderiv ℝ f x (Ward.velocity k x)) :
    HasCompactSupport ⇑d := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact ?_
  intro x hx
  by_contra hout
  apply hx
  rw [hd, image_eq_zero_of_notMem_tsupport hout, fderiv_of_notMem_tsupport ℝ hout]
  simp

#check @linear_boundary
#print axioms linear_boundary
#check @variation_compact
#print axioms variation_compact

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
