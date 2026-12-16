module

public import UniqueCFT.Analysis.Rigidity.Ward.VectorField
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! A local conformal trajectory for every finite marked configuration.
Only the germ at the initial time enters the differentiated identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.Velocity

open Filter Profile
open scoped Topology ContDiff

variable {ι : Type*} [Fintype ι]

theorem smooth_motion (Y : Velocity) : ContDiff ℝ ∞ (Y.motion (ι := ι)) :=
  contDiff_pi.mpr fun i => (Y.smooth_component i.2).comp (placeL ι i.1).contDiff

theorem trajectory (Y : Velocity) (x : Config ι) :
    ∃ X : ℝ → Config ι, X 0 = x ∧ ∀ᶠ u in 𝓝 0, HasDerivAt X (Y.motion (X u)) u := by
  have hd : ContDiffAt ℝ 1 Y.motion x := (Y.smooth_motion.of_le (by simp)).contDiffAt
  obtain ⟨X,hX,ε,he,hd'⟩ := hd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  exact ⟨X,hX,eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hd'⟩

end UniqueCFT.Rigidity.Ward.Velocity
end
