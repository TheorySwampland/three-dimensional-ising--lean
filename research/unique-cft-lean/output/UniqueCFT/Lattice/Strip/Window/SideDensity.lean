module

public import UniqueCFT.Lattice.Strip.Window.Empty
public import UniqueCFT.Lattice.Strip.Window.Side
public import UniqueCFT.Lattice.Strip.Window.Canonical

/-! A local update in either copy. The empty choice leaves that
coordinate unchanged. The continuum coefficient is independent of
the volume, buffer and choice of further mesh subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Likelihood QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Side

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {k : ℕ → ℕ}
    (u : Option Planar.Patch)

def density : TemperedField → ℝ :=
  u.elim (fun _ => 1) (fun w => w.canonical_density r)

def root (x : TemperedField) := Real.sqrt ((density r u x)⁻¹)

theorem positive (x) : 0 < density r u x := by
  cases u with
  | none => exact zero_lt_one
  | some u => exact u.canonical_positive r x

theorem root_measurable : Measurable[Coupling.globalGerm] (root r u) := by
  cases u with
  | none =>
    let _ := Coupling.globalGerm
    exact (show Measurable (fun _ : TemperedField => Real.sqrt ((1 : ℝ)⁻¹)) from measurable_const)
  | some u => exact (u.disk_ratio r).root_measurable

theorem root_bound : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |root r u x| ≤ C := by
  cases u with
  | none => exact ⟨1, .of_forall fun _ => by simp [root, density]⟩
  | some u => exact ⟨_, .of_forall (u.disk_ratio r).root_bound⟩

variable {V A : ℕ → Finset PlaneSite}

theorem version (hk : Tendsto k atTop atTop) (hV : Germ.Exhausts (a ∘ k) V)
    (h : Fits u (r.comp hk).limit.1 (fun n => V n \ A n)) :
    let s := fun n => sites u (r.comp hk).limit.1 (V n \ A n) n
    ∃ q : FieldRatio (planeLaw ν) (Coupling.law μ) Coupling.globalGerm Prod.fst
      (sample (r.comp hk)) (fun n => (s n).sites) (fun n => (s n).ring) (fun n => (s n).outer),
      q.value = density r u := by
  cases u with
  | none => exact ⟨FieldRatio.empty (positive_planeLaw ν), rfl⟩
  | some u =>
    have ht := h u rfl
    exact ⟨(u.canonical_ratio_comp r hk hV).change
      (Patch.fit_sites u _ ht) (Patch.fit_ring u _ ht) (Patch.fit_outer u _ ht), rfl⟩

end Side

end UniqueCFT.StripWindow
end
