module

public import UniqueCFT.Entropy.Planar.AEConjugate
public import UniqueCFT.Lattice.Planar.PatchKelvin
public import UniqueCFT.Lattice.Planar.Physical

/-! Inversion on local plane algebras. The reference density is
transported modulo null sets. The construction uses bounded patches
on both sides of the transformation and includes the full exterior
record when identifying the resampling operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Set Geometry.Wedge Coupling Entropy.Planar Narrow

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {φ : TemperedField ≃ᵐ TemperedField}

private theorem patch_ring (i : Patch) : CurveCover (frontier i.ring) := by
  have h : frontier i.coreᶜ ⊆ frontier i.core := by rw [frontier_compl]
  exact (i.window_cover.union i.core_cover).mono ((frontier_inter_subset i.window i.coreᶜ).trans
    (union_subset_union inter_subset_left (inter_subset_right.trans h)))

private theorem patch_outside (i : Patch) : CurveCover (frontier i.coreᶜ) := by
  rw [frontier_compl]
  exact i.core_cover

variable (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hφ : φ.symm = φ)
    (ht : AETransport globalGerm μ.toMeasure φ)
    (hg : ∀ U : Set ℂ, CurveCover (frontier U) →
      Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' U)) (localGerm U) φ)
    (D : Records μ)

include hμ in
theorem transport_stage (i j : Patch)
    (hw : Adapted μ.toMeasure (localGerm j.window) (localGerm i.window) φ)
    (hw' : Adapted μ.toMeasure (localGerm i.window) (localGerm j.window) φ.symm)
    (hn : Adapted μ.toMeasure (localGerm j.coreᶜ) (localGerm i.coreᶜ) φ)
    (hn' : Adapted μ.toMeasure (localGerm i.coreᶜ) (localGerm j.coreᶜ) φ.symm)
    (hr : Adapted μ.toMeasure (localGerm j.ring) (localGerm i.ring) φ)
    (hr' : Adapted μ.toMeasure (localGerm i.ring) (localGerm j.ring) φ.symm) :
    D.system.stage j = conjugate ht.motion (D.system.stage i) := by
  have he : D.q i ∘ φ =ᵐ[μ.toMeasure] D.q j :=
    reference_map_ae ht.preserving ht.forward
      (localGerm_le_globalGerm i.window) (localGerm_le_globalGerm j.window)
      (localGerm_mono i.ring_outside) (localGerm_mono j.ring_outside)
      hw' hn' hr hr' (D.correction i) (D.correction j)
      (D.joined (D.split (ν := ν) hμ) j) (D.reference i) (D.reference j)
  exact ht.conjugate_stage (D.correction i) (D.correction j) hw hw' hn hn' he

include hμ hφ hg

theorem stage (i : Patch) (hi : 0 ∉ closure i.window) :
    D.system.stage (i.kelvin hi) = conjugate ht.motion (D.system.stage i) := by
  have back (U V : Set ℂ) (hU : CurveCover (frontier U))
      (hV : CurveCover (frontier V)) (he : V = Geometry.Kelvin.inv ⁻¹' U) :
      Adapted μ.toMeasure (localGerm V) (localGerm U) φ ∧
        Adapted μ.toMeasure (localGerm U) (localGerm V) φ.symm := by
    subst V
    rw [hφ]
    exact ⟨hg _ hU,by simpa only [Geometry.Kelvin.preimage_preimage] using hg _ hV⟩
  have hw := back _ _ i.window_cover (i.kelvin hi).window_cover (i.kelvin_window hi)
  have hn := back _ _ (patch_outside i) (patch_outside (i.kelvin hi))
    (by rw [i.kelvin_core hi,preimage_compl])
  have hr := back _ _ (patch_ring i) (patch_ring (i.kelvin hi)) (i.kelvin_ring hi)
  exact transport_stage hμ ht D i (i.kelvin hi) hw.1 hw.2 hn.1 hn.2 hr.1 hr.2

theorem conjugate_net {E : Set ℂ} (hz : 0 ∉ closure E) :
    D.net (Geometry.Kelvin.inv ⁻¹' E) = conjugate ht.motion (D.net E) := by
  have hv : 0 ∉ E := fun h => hz (subset_closure h)
  have hu : 0 ∉ Geometry.Kelvin.inv ⁻¹' E := by
    rw [mem_preimage,Geometry.Kelvin.inv_zero]
    exact hv
  apply le_antisymm
  · apply D.system.net_le.mpr
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Patch.kelvin_surjective j (fun h => hu (hj h))
    rw [stage hμ hφ ht hg D i hi]
    exact conjugate_mono ht.motion (D.system.stage_le (i := i) ((i.kelvin_in hi).mp hj))
  rw [conjugate_le]
  apply D.system.net_le.mpr
  intro i hi
  have h : 0 ∉ closure i.window := fun hz' => hv (hi hz')
  rw [← conjugate_le,← stage hμ hφ ht hg D i h]
  exact D.system.stage_le (i := i.kelvin h) ((i.kelvin_in h).mpr hi)

include ht in
theorem net_of_germs :
    ∃ u : Motion (Space globalGerm μ.toMeasure), u (vacuum globalGerm μ.toMeasure) =
      vacuum globalGerm μ.toMeasure ∧ ∀ E : Set ℂ, IsOpen E → Bornology.IsBounded E →
        0 ∉ closure E → D.openNet (Geometry.Kelvin.inv ⁻¹' E) = conjugate u (D.openNet E) := by
  refine ⟨ht.motion,ht.vacuum_fixed,fun E ho _ hz => ?_⟩
  rw [D.openNet_eq (Geometry.Kelvin.open_preimage ho hz),D.openNet_eq ho]
  exact conjugate_net hμ hφ ht hg D hz

end UniqueCFT.Kelvin
end
