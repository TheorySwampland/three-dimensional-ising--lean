module

public import UniqueCFT.Lattice.Planar.SplitGeometry
public import UniqueCFT.Lattice.Planar.Physical
public import UniqueCFT.Lattice.Planar.SeamFinite

/-!
# Adjacent updates with a common reference buffer

Each window avoids the other core. The windows themselves may overlap.
The two updates commute, both stages embed in the larger stage, and a
reading insensitive to either core is insensitive to their union.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Coupling Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V : Set ℂ}

theorem Records.cross_apart (D : Records μ) (hs : D.system.Split)
    {i j : Patch} (h₁ : i.window ⊆ j.coreᶜ) (h₂ : j.window ⊆ i.coreᶜ) :
    Apart (D.system.stage i) (D.system.stage j) := by
  have hi : (i.core ∪ j.core) \ i.core ⊆ j.window :=
    fun _ h => j.inside (h.1.resolve_left h.2)
  have hj : (i.core ∪ j.core) \ j.core ⊆ i.window :=
    fun _ h => i.inside (h.1.resolve_right h.2)
  have hr : i.ring ⊆ (i.core ∪ j.core)ᶜ :=
    fun _ h hv => h₁ h.1 (hv.resolve_left h.2)
  have hr' : j.ring ⊆ (i.core ∪ j.core)ᶜ :=
    fun _ h hv => h₂ h.1 (hv.resolve_right h.2)
  have hc : Commute (D.correction i).op (D.correction j).op :=
    separate_commute _ _ (D.reference i) (D.reference j)
      ((hs.plane i).mono le_rfl (localGerm_mono (i.inside.trans h₁)))
      ((hs.outside (i.union j) i subset_union_left).mono le_rfl (localGerm_mono hi))
      ((hs.outside (i.union j) j subset_union_right).mono le_rfl (localGerm_mono hj))
      (localGerm_mono h₁) (localGerm_mono h₂) (localGerm_mono hr) (localGerm_mono hr')
      (localGerm_mono (compl_subset_compl.mpr subset_union_left))
      (localGerm_mono (compl_subset_compl.mpr subset_union_right))
  have hself : ∀ y ∈ insert (D.correction j).op
      (readings globalGerm (localGerm j.window) μ.toMeasure), IsSelfAdjoint y := by
    rintro y (rfl | hy)
    · exact (D.correction j).selfAdjoint
    · exact readings_selfAdjoint _ hy
  rw [Apart,System.stage,System.stage,Correction.stage_le,Correction.stage,
    VonNeumannAlgebra.commutant_commutant]
  constructor
  · apply (mem_dual_selfAdjoint hself).mpr
    rintro y (rfl | hy)
    · exact hc.symm.eq
    exact ((D.correction i).commutes (localGerm_mono h₂) hy).eq
  intro x hx
  apply (mem_dual_selfAdjoint hself).mpr
  rintro y (rfl | hy)
  · exact ((D.correction j).commutes (localGerm_mono h₁) hx).symm.eq
  exact (readings_commute _ hy _ hx).eq

namespace SplitGeometry

variable (I : SplitGeometry U V) (D : Records μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem first : I.i.window ⊆ I.j.coreᶜ := by
  rw [I.core]
  exact fun _ h hv => hv.2 (subset_closure h)

theorem second : I.j.window ⊆ I.i.coreᶜ := by
  rw [I.window]
  exact fun _ h hv => h.2 (subset_closure hv)

include hμ

theorem inner_le : D.net U ≤ D.system.stage I.i := by
  apply D.system.net_le.mpr
  intro j hj
  exact D.stage_le (D.split (ν := ν) hμ) hμ
    (subset_closure.trans (hj.trans (subset_closure.trans I.inner)))

theorem i_le : D.system.stage I.i ≤ D.system.stage I.k :=
  D.stage_le (D.split (ν := ν) hμ) hμ (subset_closure.trans I.middle)

theorem j_le : D.system.stage I.j ≤ D.system.stage I.k := by
  have hs := D.split (ν := ν) hμ
  apply D.system.stage_mono hs (D.regular hs hμ)
  · change I.j.core ⊆ I.k.core
    rw [I.core]
    exact sdiff_subset
  change I.j.window ⊆ I.k.window
  rw [I.window]
  exact sdiff_subset

theorem apart : Apart (D.system.stage I.i) (D.system.stage I.j) :=
  D.cross_apart (D.split (ν := ν) hμ) I.first I.second

include D in
theorem intersect {x : TemperedField → ℂ} (hx : Integrable x μ.toMeasure)
    (hf : AEStronglyMeasurable[localGerm I.i.coreᶜ] x μ.toMeasure)
    (hg : AEStronglyMeasurable[localGerm I.j.coreᶜ] x μ.toMeasure) :
    AEStronglyMeasurable[localGerm (I.i.core ∪ I.j.core)ᶜ] x μ.toMeasure := by
  have hs := D.split (ν := ν) hμ
  have hd : Disjoint I.i.window I.j.core := disjoint_left.mpr I.first
  have hr := D.ignore_pair hs hd hx.re hf.re hg.re
  have hi := D.ignore_pair hs hd hx.im hf.im hg.im
  apply ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul_const Complex.I)).congr
  exact Filter.Eventually.of_forall fun ω => Complex.re_add_im (x ω)

end SplitGeometry
end UniqueCFT.Entropy.Planar
end
