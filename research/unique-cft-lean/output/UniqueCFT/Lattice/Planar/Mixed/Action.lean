module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Entropy.Contact.Motion

/-! A single spatial symmetry acts on both the local quantum net and
the diagonal algebra of all magnetic readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Geometry.Wedge MeasureTheory Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped NNReal

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U W V : Set ℂ} {K L : ℝ≥0} {f : ℂ ≃ₜ ℂ}

theorem PlanePartition.pull (h : PlanePartition U W V) (hf : LipschitzWith K f.symm) :
    PlanePartition (f ⁻¹' U) (f ⁻¹' W) (f ⁻¹' V) where
  left := h.left.preimage f.continuous
  center := h.center.preimage f.continuous
  right := h.right.preimage f.continuous
  left_center := h.left_center.preimage f
  left_right := h.left_right.preimage f
  center_right := h.center_right.preimage f
  left_curve := Patch.cover_preimage hf h.left_curve
  center_curve := Patch.cover_preimage hf h.center_curve
  right_curve := Patch.cover_preimage hf h.right_curve
  seam := by
    obtain ⟨γ,u,v,huv,hγ,hs⟩ := h.seam
    refine ⟨f.symm ∘ γ,u,v,huv,hf.comp_boundedVariationOn hγ,?_⟩
    intro z hz
    obtain ⟨t,ht,he⟩ := hs (show f z ∈ ((U ∪ W) ∪ V)ᶜ from hz)
    exact ⟨t,ht,by simp [he]⟩

theorem Transport.conjugate_diagonal_le {φ : TemperedField ≃ᵐ TemperedField}
    (t : Transport globalGerm μ.toMeasure φ)
    (hm : Measurable[localGerm U,localGerm W] φ) :
    conjugate t.motion (diagonal μ W) ≤ diagonal μ U := by
  rw [conjugate_le,diagonal,algebra_le]
  intro T hT
  apply mem_conjugate.mpr
  exact reading_diagonal _ (t.reading hm hT)

theorem Transport.conjugate_diagonal {φ : TemperedField ≃ᵐ TemperedField}
    (t : Transport globalGerm μ.toMeasure φ)
    (hm : Measurable[localGerm U,localGerm W] φ)
    (hn : Measurable[localGerm W,localGerm U] φ.symm) :
    diagonal μ U = conjugate t.motion (diagonal μ W) := by
  refine le_antisymm ?_ (t.conjugate_diagonal_le hm)
  have hh := t.symm.conjugate_diagonal_le hn
  rw [t.motion_symm,conjugate_le] at hh
  exact hh

namespace Records

variable (D : Records μ) {g k : ℂ → ℂ}

def MixedAction (g : ℂ → ℂ) : Prop :=
  ∃ u : Motion (Space globalGerm μ.toMeasure),
    u (vacuum globalGerm μ.toMeasure) = vacuum globalGerm μ.toMeasure ∧
    (∀ U, D.net (g ⁻¹' U) = conjugate u (D.net U)) ∧
    ∀ W, diagonal μ (g ⁻¹' W) = conjugate u (diagonal μ W)

variable {D}

theorem MixedAction.comp (h : D.MixedAction g) (h' : D.MixedAction k) :
    D.MixedAction (g ∘ k) := by
  obtain ⟨u,hu,hA,hB⟩ := h
  obtain ⟨v,hv,hC,hD⟩ := h'
  refine ⟨v*u,show v (u _) = _ by rw [hu,hv],fun U => ?_,fun W => ?_⟩
  · rw [preimage_comp,hC,hA,conjugate_mul]
  · rw [preimage_comp,hD,hB,conjugate_mul]

theorem MixedAction.mixed (h : D.MixedAction g) :
    ∃ u : Motion (Space globalGerm μ.toMeasure),
      u (vacuum globalGerm μ.toMeasure) = vacuum globalGerm μ.toMeasure ∧
      ∀ U W, D.mixed (g ⁻¹' U) (g ⁻¹' W) = conjugate u (D.mixed U W) := by
  obtain ⟨u,hu,hA,hB⟩ := h
  refine ⟨u,hu,fun U W => ?_⟩
  rw [Records.mixed,Records.mixed,hA,hB,conjugate_join]

theorem MixedAction.exact (h : D.MixedAction g)
    (he : (D.mixed (g ⁻¹' V) (g ⁻¹' W)).commutant = D.mixed (g ⁻¹' U) (g ⁻¹' W)) :
    (D.mixed V W).commutant = D.mixed U W := by
  obtain ⟨u,_,hu⟩ := h.mixed
  rw [hu,hu,conjugate_commutant] at he
  simpa only [conjugate_inv] using congrArg (conjugate u⁻¹) he

variable (D) (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem mixedAction_of_germ (hf : LipschitzWith K f.symm) (hg : LipschitzWith L f)
    {φ : TemperedField ≃ᵐ TemperedField} (hφ : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hm : ∀ A : Set ℂ, Measurable[localGerm (f ⁻¹' A),localGerm A] φ ∧
      Measurable[localGerm A,localGerm (f ⁻¹' A)] φ.symm) : D.MixedAction f := by
  have hh := hm univ
  rw [preimage_univ] at hh
  let t : Transport globalGerm μ.toMeasure φ := ⟨hφ,hh.1,hh.2⟩
  refine ⟨t.motion,t.vacuum_fixed,
    D.conjugate_net (D.joined (D.split (ν := ν) hμ)) t hm hf hg,?_⟩
  exact fun W => t.conjugate_diagonal (hm W).1 (hm W).2

theorem mixedAction_rigid (a : Circle) (v : ℂ) :
    D.MixedAction (fun z => rotation a z - v) := by
  obtain ⟨φ,hφ,hm⟩ := exists_rigid_germ hμ a v
  have hl := Patch.planeMotion_lipschitz a v
  exact D.mixedAction_of_germ (f := planeMotion a v) (φ := φ) hμ hl.2 hl.1 hφ hm

end Records
end UniqueCFT.Entropy.Planar
end
