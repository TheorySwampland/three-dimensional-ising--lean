module

public import UniqueCFT.Entropy.Planar.Dual.Support
public import UniqueCFT.Lattice.Planar.Records
public import UniqueCFT.Lattice.Planar.Regular
public import UniqueCFT.Lattice.Planar.Exterior

/-!
# Mixed quantum and classical planar regions

The full local algebra acts on the quantum region, while the
classical region carries all bounded multiplication readings of its
plane germ. The two opposite mixed algebras share the classical region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

structure PlanePartition (U W V : Set ℂ) : Prop where
  left : IsOpen U
  center : IsOpen W
  right : IsOpen V
  left_center : Disjoint U W
  left_right : Disjoint U V
  center_right : Disjoint W V
  left_curve : CurveCover (frontier U)
  center_curve : CurveCover (frontier W)
  right_curve : CurveCover (frontier V)
  seam : CurveCover ((U ∪ W) ∪ V)ᶜ

variable {U W V A B : Set ℂ} {μ : FieldLaw} {ν : CriticalState}
    {p : NormalizationTest} {a : ℕ → ℝ}

theorem PlanePartition.swap (h : PlanePartition U W V) : PlanePartition V W U where
  left := h.right
  center := h.center
  right := h.left
  left_center := h.center_right.symm
  left_right := h.left_right.symm
  center_right := h.left_center.symm
  left_curve := h.right_curve
  center_curve := h.center_curve
  right_curve := h.left_curve
  seam := by simpa only [union_assoc,union_comm,union_left_comm] using h.seam

def diagonal (μ : FieldLaw) (W : Set ℂ) : VonNeumannAlgebra (Space globalGerm μ.toMeasure) :=
  algebra (fun A => readings globalGerm (localGerm A) μ.toMeasure) W

theorem reading_diagonal (W : Set ℂ) :
    readings globalGerm (localGerm W) μ.toMeasure ⊆ diagonal μ W :=
  fun _ hx => mem_algebra (S := fun A => readings globalGerm (localGerm A) μ.toMeasure) hx

theorem diagonal_mono (μ : FieldLaw) : Monotone (diagonal μ) :=
  algebra_mono (fun _ _ h => readings_mono (localGerm_mono h))

theorem diagonal_apart (μ : FieldLaw) (A B : Set ℂ) : Apart (diagonal μ A) (diagonal μ B) :=
  algebra_apart (fun _ hx => (readings_selfAdjoint _ hx).star_eq.symm ▸ hx)
    fun x hx y hy => (readings_commute x hx y hy).eq

namespace Records

variable (D : Records μ)

def mixed (U W : Set ℂ) := join (D.net U) (diagonal μ W)

theorem mixed_mono (hu : U ⊆ A) (hw : W ⊆ B) : D.mixed U W ≤ D.mixed A B :=
  join_mono (D.isotone hu) (diagonal_mono μ hw)

theorem diagonal_local (hd : Disjoint U W) : Apart (D.net U) (diagonal μ W) := by
  apply D.system.net_le.mpr
  intro i hi
  apply Apart.symm
  rw [Apart,diagonal,algebra_le]
  intro x hx
  have hsub : W ⊆ i.coreᶜ := disjoint_left.mp
    (hd.symm.mono_right (i.inside.trans (subset_closure.trans hi)))
  exact (D.correction i).exterior_commutes (readings_mono (localGerm_mono hsub) hx)

theorem diagonal_le (hμ : IsSubsequentialScalingLimit ν p a μ) (ho : IsOpen A)
    (hc : CurveCover (frontier U)) (hi : interior U ⊆ A) :
    diagonal μ U ≤ D.net A :=
  algebra_le.mpr fun _ hx => D.readings_of_interior (locallyGenerated (ν := ν) hμ) hc ho hi hx

theorem mixed_local (hμ : IsSubsequentialScalingLimit ν p a μ) (h : PlanePartition U W V) :
    Apart (D.mixed U W) (D.mixed V W) :=
  (((D.planarLocal (D.split (ν := ν) hμ) hμ).locality h.left_right).join_right
    (D.diagonal_local h.left_center)).join_left
      ((D.diagonal_local h.center_right.symm).symm.join_right (diagonal_apart _ _ _))

end Records
end UniqueCFT.Entropy.Planar
end
