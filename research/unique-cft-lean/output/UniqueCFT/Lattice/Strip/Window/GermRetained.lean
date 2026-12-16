module

public import UniqueCFT.Lattice.Strip.Window.GermRealization
public import UniqueCFT.Lattice.Strip.Window.GermOrder

/-! The two retained germ spaces after deleting a patch on each copy.
Their product is compressed to the physical time-zero Hilbert space;
the inclusion of germs follows from inclusion of the finite records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    {hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure}
    {hX : MeasurePreserving X μ ρ}
    {P Q R : Submodule ℝ (Lp ℝ 2 ρ)}

def retained (P Q R : Submodule ℝ (Lp ℝ 2 ρ)) : Submodule ℝ (Space P) :=
  (productSpace Q R).comap (productSpace P P).subtype

omit [IsProbabilityMeasure ρ] in
instance retained_projection : (retained P Q R).HasOrthogonalProjection := by
  have hc : IsClosed (retained P Q R : Set (Space P)) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal
  have : CompleteSpace (retained P Q R) := hc.completeSpace_coe
  infer_instance

omit [IsProbabilityMeasure ρ] in
theorem retained_mem (v : Space P) : v ∈ retained P Q R ↔ v.val ∈ productSpace Q R := Iff.rfl

variable [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection]
    {P₀ : ℕ → Pair} (b : ∀ n, Buffer (P₀ n)) (h : Limit hσ hX P (fun n => (b n).volume))

-- Finite patch types carry the record labels and both auxiliary indices.
set_option synthInstance.maxSize 512

theorem unchanged_limit
    (s : ∀ n, Patch ((b n).volume \ (P₀ n).first))
    (t : ∀ n, Patch ((b n).volume \ (P₀ n).second))
    (hs : Limit hσ hX Q (fun n => (b n).volume \ (s n).sites))
    (ht : Limit hσ hX R (fun n => (b n).volume \ (t n).sites)) :
    GermLimit (realization (hσ := hσ) (hX := hX) (P := P) b h).embed (retained P Q R) (fun n => recordSpace (μ.prod μ)
      ((realization (hσ := hσ) (hX := hX) (P := P) b h).measurable_unchanged s t n)) := by
  have hq : Q ≤ P := hs.le h (Eventually.of_forall fun _ => Finset.sdiff_subset)
  have hr : R ≤ P := ht.le h (Eventually.of_forall fun _ => Finset.sdiff_subset)
  let : ((productSpace Q R).comap (productSpace P P).subtype).HasOrthogonalProjection :=
    retained_projection (P := P) (Q := Q) (R := R)
  intro u x hu
  exact GermLimit.compress (hs.prod ht) (productSpace_mono hq hr) (x := x) (u := u) hu

theorem patchSpace_limit
    (s : ∀ n, Patch ((b n).volume \ (P₀ n).first))
    (t : ∀ n, Patch ((b n).volume \ (P₀ n).second))
    (hs : Limit hσ hX Q (fun n => (b n).volume \ (s n).sites))
    (ht : Limit hσ hX R (fun n => (b n).volume \ (t n).sites)) :
    GermLimit (realization (hσ := hσ) (hX := hX) (P := P) b h).embed (retained P Q R) ((realization (hσ := hσ) (hX := hX) (P := P) b h).patchSpace s t) := by
  apply (realization (hσ := hσ) (hX := hX) (P := P) b h).patchSpace_limit s t
  exact unchanged_limit (hσ := hσ) (hX := hX) b h s t hs ht

end UniqueCFT.StripWindow.Germ
end
