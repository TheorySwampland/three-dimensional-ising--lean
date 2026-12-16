module

public import UniqueCFT.Lattice.Planar.Rigid
public import UniqueCFT.Lattice.Planar.Cover
public import UniqueCFT.Lattice.Planar.Union
public import UniqueCFT.Lattice.Reserve.Proof
public import UniqueCFT.Entropy.FiniteChain.FieldLaw
public import UniqueCFT.Entropy.Planar.Basis.Matrix
public import UniqueCFT.Entropy.Planar.Nested.System
public import UniqueCFT.Entropy.Planar.Nested.Separate
public import UniqueCFT.Entropy.Contact.SeamCover

/-! Actual time-zero stages have abelian full corners and arbitrarily
many conditional events. A joint-event splitting suffices both for
matrix approximation and for the uniqueness of the update under rigid
changes of coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hs : D.system.Split)

include hs

theorem joined (i : Patch) :
    lpMeas ℂ ℂ globalGerm 2 μ.toMeasure ≤
      lpMeas ℂ ℂ (localGerm i.window ⊔ localGerm i.coreᶜ) 2 μ.toMeasure := by
  rw [sup_comm]
  have he : JointEvents μ.toMeasure globalGerm (localGerm i.coreᶜ) (localGerm i.window) :=
    (hs.plane i).mono le_rfl (localGerm_mono i.inside)
  exact he.lpMeas_le (localGerm_le _) (localGerm_le_globalGerm _) (localGerm_le_globalGerm _)

theorem rigid_of_split (hμ : IsSubsequentialScalingLimit ν p mesh μ) :
    Sweep.PlanarRigid (vacuum globalGerm μ.toMeasure) D.net :=
  D.rigid (D.joined hs) hμ

theorem regular (hμ : IsSubsequentialScalingLimit ν p mesh μ) (i : Patch) :
    D.system.Regular i :=
  ⟨D.joined hs i, D.reference i,
    exists_reserve hμ i.inside (by change (interior i.core).Nonempty; rw [i.open_core.interior_eq]; exact i.nonempty)⟩

theorem stage_le (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {i j : Patch} (hi : i.window ⊆ j.core) :
    D.system.stage i ≤ D.system.stage j :=
  D.system.stage_mono_of_inside hs (D.regular hs hμ) hi

theorem matrix (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {A : Set ℂ} (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    Approximable (D.net A) := by
  let := space_separable globalGerm μ.toMeasure
  rcases A.eq_empty_or_nonempty with rfl | ha
  · exact D.system.empty_approximable Patch.window_nonempty
  exact D.system.approximable (D.regular hs hμ)
    (D.system.cofinal_of_cover ho hb (D.covers_compact ho ha)
      (fun _ _ hi => D.stage_le hs hμ (subset_closure.trans hi)))

theorem update_commute (hμ : IsSubsequentialScalingLimit ν p mesh μ) (i j : Patch)
    (hij : Disjoint i.window j.window) : Commute (D.update i) (D.update j) :=
  D.system.commute_of_disjoint hs (D.regular hs hμ) Patch.exists_union i j hij

theorem planarLocal (hμ : IsSubsequentialScalingLimit ν p mesh μ) :
    Sweep.PlanarLocal D.net :=
  D.system.planar_local (D.update_commute hs hμ) (fun _ => D.matrix hs hμ)

theorem circleCover {r : ℝ} (h : D.system.SeamRecords r) :
    Sweep.CircleCover D.net r :=
  D.system.circleCover hs D.reference h

end UniqueCFT.Entropy.Planar.Records
end
