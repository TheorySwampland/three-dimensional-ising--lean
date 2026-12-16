module

public import UniqueCFT.Lattice.Planar.Records
public import UniqueCFT.Lattice.Planar.Transform
public import UniqueCFT.Entropy.Planar.Conjugate
public import UniqueCFT.Entropy.Planar.ReferenceMap

/-! The bulk law implements rigid covariance of the plane net. The
reference densities in different frames need not have been chosen
equivariantly. Their equality after transport follows from the
conditional law and generation of the full plane record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Set
open scoped NNReal

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {K L : ℝ≥0} {f : ℂ ≃ₜ ℂ} {φ : TemperedField ≃ᵐ TemperedField}
    (D : Records μ)
    (hj : ∀ i : Patch, lpMeas ℂ ℂ globalGerm 2 μ.toMeasure ≤ lpMeas ℂ ℂ
      (localGerm i.window ⊔ localGerm i.coreᶜ) 2 μ.toMeasure)
    (ht : Transport globalGerm μ.toMeasure φ)
    (hr : ∀ A : Set ℂ, Measurable[localGerm (f ⁻¹' A), localGerm A] φ ∧
      Measurable[localGerm A, localGerm (f ⁻¹' A)] φ.symm)

include hj

section Frame

include hr

theorem conjugate_stage (hf : LipschitzWith K f.symm) (i : Patch) :
    D.system.stage (i.pull hf) = conjugate ht.motion (D.system.stage i) := by
  have he : D.q i ∘ φ =ᵐ[μ.toMeasure] D.q (i.pull hf) :=
    reference_map ht.preserving ht.forward
      (localGerm_le_globalGerm i.window) (localGerm_le_globalGerm (i.pull hf).window)
      (localGerm_mono i.ring_outside) (localGerm_mono (i.pull hf).ring_outside)
      (hr i.window).2 (hr i.coreᶜ).2 (hr i.ring).1 (hr i.ring).2
      (D.correction i) (D.correction (i.pull hf)) (hj (i.pull hf))
      (D.reference i) (D.reference (i.pull hf))
  exact ht.conjugate_stage (D.correction i) (D.correction (i.pull hf))
    (hr i.window).1 (hr i.window).2 (hr i.coreᶜ).1 (hr i.coreᶜ).2 he

theorem conjugate_net (hf : LipschitzWith K f.symm) (hg : LipschitzWith L f) (A : Set ℂ) :
    D.net (f ⁻¹' A) = conjugate ht.motion (D.net A) := by
  apply le_antisymm
  · apply D.system.net_le.mpr
    intro j hj'
    obtain ⟨i, rfl⟩ := Patch.pull_surjective hf hg j
    rw [D.conjugate_stage hj ht hr hf]
    exact conjugate_mono ht.motion (D.system.stage_le (i := i) ((i.pull_in hf).mp hj'))
  · rw [conjugate_le]
    apply D.system.net_le.mpr
    intro i hi
    rw [← conjugate_le, ← D.conjugate_stage hj ht hr hf]
    exact D.system.stage_le (i := i.pull hf) ((i.pull_in hf).mpr hi)

end Frame

theorem rigid (hμ : IsSubsequentialScalingLimit ν p mesh μ) :
    Sweep.PlanarRigid (vacuum globalGerm μ.toMeasure) D.net := by
  intro a v
  obtain ⟨ψ, hψ, hm⟩ := exists_rigid_germ hμ a v
  have hg := hm univ
  rw [preimage_univ] at hg
  let t : Transport globalGerm μ.toMeasure ψ := ⟨hψ, hg.1, hg.2⟩
  have hl := Patch.planeMotion_lipschitz a v
  exact ⟨t.motion, t.vacuum_fixed, fun A _ _ =>
    D.conjugate_net hj t (f := planeMotion a v) hm hl.2 hl.1 A⟩

end UniqueCFT.Entropy.Planar.Records
end
