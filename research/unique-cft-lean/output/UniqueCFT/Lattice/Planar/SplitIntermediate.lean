module

public import UniqueCFT.Lattice.Planar.SplitGeometryJoint
public import UniqueCFT.Lattice.Planar.SplitStage
public import UniqueCFT.Entropy.Planar.Split.Model

/-! The local split for a three-window geometry reduces to one
normalized projection in the large stage. All matrix units are on the
original complex Hilbert space of the physical plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Set Coupling PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V : Set ℂ}

private def trivialUnits (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : TypeI.Units H Unit where
  e _ _ := 1
  mul _ _ _ := one_mul _
  zero _ _ _ _ h := (h (Subsingleton.elim _ _)).elim
  adj _ _ := star_one _
  total x := by simp

theorem Records.split_empty (D : Records μ) (V : Set ℂ) :
    Nonempty (TypeI.Split (D.net ∅) (D.net V)) := by
  let := space_separable globalGerm μ.toMeasure
  apply TypeI.split_of_inner (trivialUnits _) (fun _ _ => one_mem _)
  intro z _
  have he : D.net ∅ ≤ dual {z} := by
    apply D.system.net_le.mpr
    intro i hi
    obtain ⟨x,hx⟩ := i.window_nonempty
    exact (hi (subset_closure hx)).elim
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hx =>
    (mem_dual.mp (he hx) z (Or.inl rfl)).symm

namespace SplitGeometry

variable (I : SplitGeometry U V)

theorem ring_shared : I.i.ring ⊆ (I.i.core ∪ I.j.core)ᶜ :=
  fun _ h he => I.first h.1 (he.resolve_left h.2)

theorem inside_k : I.i.window ⊆ I.k.core := subset_closure.trans I.middle

theorem far_shared : I.k.coreᶜ ⊆ (I.i.core ∪ I.j.core)ᶜ := by
  apply compl_subset_compl.mpr
  rw [I.core]
  exact union_subset (I.i.inside.trans I.inside_k) sdiff_subset

theorem far_i : I.k.coreᶜ ⊆ I.i.coreᶜ :=
  I.far_shared.trans (compl_subset_compl.mpr subset_union_left)

theorem far_j : I.k.coreᶜ ⊆ I.j.coreᶜ :=
  I.far_shared.trans (compl_subset_compl.mpr subset_union_right)

variable (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
include hμ

theorem split_of_corner {t : TemperedField → ℝ}
    (d : Correction globalGerm (localGerm I.k.coreᶜ) μ.toMeasure t)
    (hr : Reference μ.toMeasure (localGerm I.i.ring) (localGerm I.k.coreᶜ) ⊥ t)
    (hi : D.update I.i * d.op = d.op) (hj : D.update I.j * d.op = d.op)
    (hd : d.op ∈ D.system.stage I.k) :
    Nonempty (TypeI.Split (D.net U) (D.net V)) := by
  let := space_separable globalGerm μ.toMeasure
  have hs := D.split (ν := ν) hμ
  have hj' := D.regular hs hμ I.j
  obtain ⟨u,hu⟩ := (D.correction I.j).units (localGerm_le_globalGerm _)
    (D.joined hs I.j) (D.reference I.j) (localGerm_mono I.j.ring_outside)
    (localGerm_mono I.j.ring_inside) hj'.events
  have hres := (D.correction I.i).reserve (localGerm_le_globalGerm I.i.window)
    (D.regular hs hμ I.i).events
  have hlt : D.system.stage I.k ≤ D.net V := D.system.stage_le (i := I.k) I.outer
  exact (D.correction I.i).split_of_projection (D.correction I.j) d (D.reference I.i)
    (localGerm_mono I.i.ring_outside) (localGerm_mono I.i.ring_inside)
    (localGerm_le_globalGerm _) (D.joined hs I.i) hres (I.apart D hμ)
    u hu (localGerm_le_globalGerm _) (localGerm_mono I.far_shared)
    (localGerm_mono I.ring_shared) (I.joint (ν := ν) hμ) (I.intersect D hμ)
    hr hi hj (I.inner_le D hμ) ((I.i_le D hμ).trans hlt) ((I.j_le D hμ).trans hlt) (hlt hd)

end SplitGeometry
end UniqueCFT.Entropy.Planar
end
