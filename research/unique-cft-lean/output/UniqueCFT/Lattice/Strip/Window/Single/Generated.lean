module

public import UniqueCFT.Lattice.Strip.Window.Single.Update
public import UniqueCFT.Lattice.Strip.Window.Single.Read
public import UniqueCFT.Entropy.MatrixClosure
public import Mathlib.Algebra.Star.Subalgebra

/-! Real local operators on the plane germ. A single support sequence
works for every fixed word whose open reference windows lie compactly
inside the physical region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open Coupling (localGerm)
open ContinuousLinearMap

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    {U : Set ℂ} {x : Plane μ →L[ℝ] Plane μ}

def generators (U : Set ℂ) : Set (Plane μ →L[ℝ] Plane μ) :=
  {x | (∃ u : Planar.Patch, closure u.window ⊆ U ∧ x = update r u) ∨
    ∃ (u : Planar.Patch) (f : TemperedField → ℝ)
      (hf : Measurable[localGerm u.window] f) (hb : ∀ᵐ z ∂μ.toMeasure, |f z| ≤ 1),
      closure u.window ⊆ U ∧ x = reading u hf hb}

def Generated (U : Set ℂ) : StarSubalgebra ℝ (Plane μ →L[ℝ] Plane μ) :=
  StarAlgebra.adjoin ℝ (generators r U)

theorem update_mem (u : Planar.Patch) (hu : closure u.window ⊆ U) :
    update r u ∈ Generated r U :=
  StarAlgebra.subset_adjoin ℝ (generators r U) (Or.inl ⟨u, hu, rfl⟩)

theorem reading_mem (u : Planar.Patch) (hu : closure u.window ⊆ U)
    {f : TemperedField → ℝ} (hf : Measurable[localGerm u.window] f)
    (hb : ∀ᵐ z ∂μ.toMeasure, |f z| ≤ 1) : reading u hf hb ∈ Generated r U :=
  StarAlgebra.subset_adjoin ℝ (generators r U) (Or.inr ⟨u, f, hf, hb, hu, rfl⟩)

abbrev Recovered (x : Plane μ →L[ℝ] Plane μ) :=
  Recoverable (fun n => representation (Pattern (S n)) (Pattern (V n \ S n)))
    (coupling r hs hV).compare x

def recoveredAlgebra : StarSubalgebra ℝ (Plane μ →L[ℝ] Plane μ) where
  carrier := {x | Recovered r hs hV x}
  mul_mem' := Recoverable.mul
  add_mem' := Recoverable.add
  star_mem' := Recoverable.star
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Recoverable.smul (x := (1 : Plane μ →L[ℝ] Plane μ))
      ⟨_, identity_approximation r hs hV⟩ c

/-- Containment is eventual separately for each compactly supported
generator. No simultaneous cutoff over all windows is needed. -/
def Contains (r : UniqueCFT.Transfer.Realization ν p a μ) (S : ℕ → Finset PlaneSite)
    (U : Set ℂ) : Prop :=
  ∀ u : Planar.Patch, closure u.window ⊆ U → ∀ᶠ n in atTop, u.windowSites r.limit.1 n ⊆ S n

theorem generated_le (hwin : Contains r S U) : Generated r U ≤ recoveredAlgebra r hs hV := by
  apply StarAlgebra.adjoin_le
  rintro y (⟨u, hu, rfl⟩ | ⟨u, f, hf, hb, hu, rfl⟩)
  · exact ⟨_, update_approximation r hs hV u (hwin u hu)⟩
  · obtain ⟨g, _, ht⟩ := reading_approximation r hs hV u hf hb (hwin u hu)
    exact ⟨_, ht⟩

theorem separable (μ : FieldLaw) : TopologicalSpace.SeparableSpace (Plane μ) := by
  have := UniqueCFT.Transfer.field_separable μ
  infer_instance

theorem approximation (hwin : Contains r S U) (hx : x ∈ Generated r U) :
    ∃ X, (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ Approximates r hs hV X x := by
  have := separable μ
  exact Recoverable.uniform (generated_le r hs hV hwin hx) (coupling r hs hV).contractive

end Single

end UniqueCFT.StripWindow
end
