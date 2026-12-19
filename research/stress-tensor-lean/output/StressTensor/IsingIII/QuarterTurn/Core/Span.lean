module

public import StressTensor.IsingIII.QuarterTurn.Core.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Basic

/-! The exterior probes span a core in the graph norm of the magnetic
quarter turn. In particular their original sphere vectors are total
over the complex numbers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.OPE.Buffered
open StressTensor.IsingIII.DoubleCone (Vh)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {a : ℕ → ℝ} (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {x y : GNS.space R}

include h

/-- Both components are in the original magnetic Hilbert space. -/
def probe (i : RadialSpin.Intrinsic.Site) : Double.Space (GNS.space R) :=
  Double.pair (toPhysical h p ha (embed (outer h p ha i)))
    (Vh h (Magnetic.vector h (fun j => Wick.timeMirror.motion (i.2.val j))))

theorem probe_graph (i : RadialSpin.Intrinsic.Site) :
    E R (probe h p ha i).fst (probe h p ha i).snd := by
  simpa only [inv_one, one_smul] using! turn_exterior h p ha i.2.property zero_lt_one le_rfl

theorem probe_iff :
    E R x y ↔ ∀ i, ⟪(probe h p ha i).fst, y⟫_ℂ = ⟪(probe h p ha i).snd, x⟫_ℂ := by
  refine ⟨fun he i => (Graph.inner (probe_graph h p ha i) he).symm, fun he => ?_⟩
  have hg : E R (Vh h ((Vh h).symm x)) (toPhysical h p ha ((toPhysical h p ha).symm y)) := by
    apply (pairing_exterior_iff h p ha).mpr
    intro n Y hY
    rw [← (Vh h).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      ← (toPhysical h p ha).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact he ⟨n, Y, hY⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hg

theorem probe_orthogonal {w : Double.Space (GNS.space R)} :
    w ∈ (Submodule.span ℂ (Set.range (probe h p ha)))ᗮ ↔ E R w.snd (-w.fst) := by
  rw [probe_iff h p ha]
  constructor
  · intro hw i
    have hi := (Submodule.mem_orthogonal _ _).mp hw _
      (Submodule.subset_span (Set.mem_range_self i))
    change ⟪(probe h p ha i).fst, w.fst⟫_ℂ + ⟪(probe h p ha i).snd, w.snd⟫_ℂ = 0 at hi
    rw [inner_neg_right, eq_neg_iff_add_eq_zero.mpr hi, neg_neg]
  · intro he
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      change ⟪(probe h p ha i).fst, w.fst⟫_ℂ + ⟪(probe h p ha i).snd, w.snd⟫_ℂ = 0
      rw [← he, inner_neg_right, add_neg_cancel]
    | zero => exact inner_zero_left _
    | add v u _ _ hv hu => rw [inner_add_left, hv, hu, zero_add]
    | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]

/-- The two limits in the graph can always be taken with the same
finite linear combinations of exterior words. -/
theorem probe_core :
    Double.pair x y ∈ (Submodule.span ℂ (Set.range (probe h p ha))).topologicalClosure ↔
      E R x y := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  constructor
  · intro hv
    apply (probe_iff h p ha).mpr
    intro i
    let v := probe h p ha i
    have hw : Double.pair (-v.snd) v.fst ∈ (Submodule.span ℂ (Set.range (probe h p ha)))ᗮ := by
      apply (probe_orthogonal h p ha).mpr
      change E R v.fst (- -v.snd)
      rw [neg_neg]
      exact probe_graph h p ha i
    have ht := (Submodule.mem_orthogonal _ _).mp hv _ hw
    change ⟪-v.snd, x⟫_ℂ + ⟪v.fst, y⟫_ℂ = 0 at ht
    rw [inner_neg_left, add_comm, ← sub_eq_add_neg, sub_eq_zero] at ht
    exact ht
  · intro hg
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro w hw
    have hi := Graph.inner hg ((probe_orthogonal h p ha).mp hw)
    change ⟪x, w.fst⟫_ℂ + ⟪y, w.snd⟫_ℂ = 0
    rw [hi, inner_neg_right, add_neg_cancel]

theorem exterior_total :
    Wick.Total (fun i => embed (outer h p ha i)) := by
  rw [Wick.Total, Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  have hg : E R (Vh h 0) (toPhysical h p ha u) := by
    apply (pairing_exterior_iff h p ha).mpr
    intro n Y hY
    rw [inner_zero_right]
    exact (Submodule.mem_orthogonal _ _).mp hu _
      ((Submodule.le_topologicalClosure _) (Submodule.subset_span
        ⟨⟨n, Y, hY⟩, rfl⟩))
  have hz := Graph.smul hg 0
  rw [map_zero] at hg
  rw [zero_smul, zero_smul] at hz
  apply (toPhysical h p ha).injective
  rw [map_zero]
  exact hg.unique hz

end StressTensor.IsingIII.QuarterTurn
end
