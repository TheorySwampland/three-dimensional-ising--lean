module

public import UniqueCFT.Lattice.Mixing.Shell
import UniqueCFT.Lattice.ExternalField.Critical

/-! An exterior spin test can be predicted from a smaller concentric
shell with uniform norm at most twice its absolute first moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit

/-- Reverse the order of the two finite blocks in the odds estimate. -/
theorem crossRatio_reverse {V : Type*} [Fintype V] {J : V → V → ℝ} {g : V → ℝ}
    {S T : Finset V} {C : ℝ} (h : CrossRatioBound (blockWeight J g S T) C) :
    CrossRatioBound (blockWeight J g T S) C := by
  have he : blockWeight J g T S = fun v u => blockWeight J g S T u v := by
    funext v u
    unfold blockWeight
    exact Finset.sum_congr rfl fun _ _ => if_congr and_comm rfl rfl
  rw [he]
  exact h.transpose

/-- Choose the dilation once for all finite domains, radii, and exterior tests. -/
theorem exists_outer_project (ν : CriticalState) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ (D : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ H : (↥D → Bool) → ℝ, SpinLocal (outside D o R) H → ∀ σ,
        |project (coupling (graph D)) (surface D o r) H σ| ≤
          2 * DSS.average (coupling (graph D)) 0 (fun τ => |H τ|) := by
  obtain ⟨a, A, ha, _, he⟩ := exists_exterior_crossRatio ν
  obtain ⟨b, _, hb⟩ := exists_density_cost_le_half ν A
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro D o r R hr hR H hH σ
  have ha' := (Nat.mul_le_mul_right r (le_max_left a b)).trans hR
  have hb' := (Nat.mul_le_mul_right r (le_max_right a b)).trans hR
  have hc := he D o r R hr ha' (surface D o r) (outside D o R)
    (fun _ hx => (mem_surface.mp hx).le) (fun _ hy => mem_outside.mp hy) 0
  have h₂ : 1 + A * Real.sqrt (density ν R / density ν r) ≤ 2 := by
    linarith only [hb r R hr hb']
  exact project_bound_of_crossRatio _ _ _ H
    (crossRatio_reverse (hc.mono (blockWeight_nonneg _ _ _ _) h₂)) (by norm_num) hH σ

/-- The shell prediction gives exactly the same pairing with any observable
supported inside that shell, including its boundary. -/
theorem outer_project_pair {D : Finset Site} {o : Site} {r R : ℕ} (hR : r ≤ R)
    {F H : (↥D → Bool) → ℝ} (hF : SpinLocal (inside D o r) F)
    (hH : SpinLocal (outside D o R) H) :
    DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) =
      DSS.average (coupling (graph D)) 0
        (fun σ => F σ * project (coupling (graph D)) (surface D o r) H σ) := by
  exact (average_project_outside D o r F H hF (hH.mono (outside_anti D o r hR))).symm

end UniqueCFT.Mixing
end
