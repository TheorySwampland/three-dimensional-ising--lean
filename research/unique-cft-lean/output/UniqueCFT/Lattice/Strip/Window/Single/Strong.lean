module

public import UniqueCFT.Lattice.Strip.Window.Single.Generated
public import UniqueCFT.Entropy.MatrixDense

/-! Strong-star recovery from the real local algebra on arbitrary
further lattice subsequences. The preliminary finite-vector tests may
have unbounded operator norms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open ContinuousLinearMap

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    {U : Set ℂ} {x : Plane μ →L[ℝ] Plane μ}

def FiniteClosure (r : UniqueCFT.Transfer.Realization ν p a μ) (U : Set ℂ)
    (x : Plane μ →L[ℝ] Plane μ) : Prop :=
  ∀ D : Finset (Plane μ), ∀ ε : ℝ, 0 < ε → ∃ y ∈ Generated r U,
    ∀ z ∈ D, dist (x z) (y z) < ε ∧ dist (adjoint x z) (adjoint y z) < ε

theorem strong_closure (hwin : Contains r S U) (h : FiniteClosure r U x) :
    ∃ X, (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ Approximates r hs hV X x := by
  have := separable μ
  have hj := (coupling r hs hV).contractive
  apply Recoverable.uniform _ hj
  apply Recoverable.strong_closure hj
  intro D ε hε
  obtain ⟨y, hy, hd⟩ := h D ε hε
  exact ⟨y, generated_le r hs hV hwin hy, fun z hz =>
    ⟨(dist_comm _ _).trans_lt (hd z hz).1, (dist_comm _ _).trans_lt (hd z hz).2⟩⟩

variable {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)

theorem correction_comp (u : Planar.Patch) :
    correction (r.comp hk) u = correction r u := by
  let hv := Germ.disks_exhaust (r.comp hk).limit.1
  have he : u.canonical_density (r.comp hk) ∘ Prod.fst =ᵐ[Coupling.law μ]
      u.canonical_density r ∘ Prod.fst :=
    u.density_unique (r.comp hk) hv hv (u.disk_ratio (r.comp hk))
      (u.canonical_ratio_comp r hk hv)
  apply ContinuousLinearMap.ext
  intro x
  apply (embed μ).injective
  apply Lp.ext
  have hh (r' : UniqueCFT.Transfer.Realization ν p (a ∘ k) μ) :
      embed μ (correction r' u x) =ᵐ[Coupling.law μ]
        fun z => Real.sqrt ((u.canonical_density r' z.1)⁻¹) * embed μ x z :=
    multiply_embed (u.disk_ratio r').root_measurable
      ⟨_, .of_forall (u.disk_ratio r').root_bound⟩ x
  have hi : embed μ (correction r u x) =ᵐ[Coupling.law μ]
      fun z => Real.sqrt ((u.canonical_density r z.1)⁻¹) * embed μ x z :=
    multiply_embed (u.disk_ratio r).root_measurable
      ⟨_, .of_forall (u.disk_ratio r).root_bound⟩ x
  filter_upwards [hh (r.comp hk), hi, he] with z h₁ h₂ hz
  simp only [Function.comp_apply] at hz
  rw [h₁, h₂, hz]

theorem update_comp (u : Planar.Patch) :
    update (r.comp hk) u = update r u := by
  rw [update, correction_comp r hk, update]

theorem generated_comp : Generated (r.comp hk) U = Generated r U := by
  have he : generators (r.comp hk) U = generators r U := by
    ext y
    simp only [generators, Set.mem_ofPred_eq, update_comp r hk]
  rw [Generated, he, Generated]

theorem FiniteClosure.comp (h : FiniteClosure r U x) : FiniteClosure (r.comp hk) U x := by
  unfold FiniteClosure
  rw [generated_comp r hk]
  exact h

end Single

end UniqueCFT.StripWindow
end
