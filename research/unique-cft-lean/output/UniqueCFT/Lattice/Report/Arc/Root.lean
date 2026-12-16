module

public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.ReverseSourceBox
public import UniqueCFT.Lattice.Report.Null.Resampling.Action
import Mathlib.Tactic.Positivity

/-! A radial direction supplies one ordered density at the origin.
Every spatial seminorm of this density is bounded by the original
Banach norm. A representation over an algebra is read coordinatewise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open Radial (Space Weight sourceCost source_boxBound density)
open scoped TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A]

theorem box_probes (w : Weight) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {C : ℝ} {f : (Site → Y) → ℝ}, BoxBound w C f →
      ∀ z : Probe Y, z.weight^p * |z.read f| ≤ D*C := by
  obtain ⟨D,hD,h⟩ := Resampling.geometric_control (inv_nonneg.mpr w.pos.le) w.decay p
  refine ⟨max 1 D,zero_le_one.trans (le_max_left _ _),?_⟩
  intro C f hf z
  cases z with
  | point x =>
    rw [Probe.weight,one_pow,one_mul,Probe.point_apply]
    exact (hf.size x).trans (le_mul_of_one_le_left hf.nonneg (le_max_left _ _))
  | variation m x y hxy =>
    rw [Probe.weight,Probe.variation_apply]
    refine (mul_le_mul_of_nonneg_left (hf.localize m x y hxy) (by positivity)).trans ?_
    rw [mul_comm C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h 0 m (by simp)).trans (le_max_right 1 D)) hf.nonneg

variable [Fintype Y]

theorem density_box (w : Weight) (a : Y) (q : Space Y) :
    BoxBound w (sourceCost w 0 * ‖q‖) (fun x => density w a x q) := by
  have he : Radial.source w a q 0 = fun x => density w a x q := by
    funext x
    rw [Radial.source,show Radial.shift 0 x = x from funext fun j => congrArg x (add_zero j)]
  exact he ▸ source_boxBound w a q 0 (zero_box 0)

set_option synthInstance.maxHeartbeats 120000 in
def root (w : Weight) (a : Y) : Space Y →ₗ[ℝ] ↥(localized Y) where
  toFun q := ⟨fun x => density w a x q,fun p => by
    obtain ⟨D,hD,h⟩ := box_probes (Y := Y) w p
    exact ⟨_,mul_nonneg hD (density_box w a q).nonneg,h (density_box w a q)⟩⟩
  map_add' q v := Subtype.ext (funext fun x => map_add (density w a x) q v)
  map_smul' c q := Subtype.ext (funext fun x => map_smul (density w a x) c q)

theorem root_apply (w : Weight) (a : Y) (q : Space Y) (x : Site → Y) :
    (root w a q).val x = density w a x q := rfl

set_option synthInstance.maxHeartbeats 120000 in
theorem root_continuous (w : Weight) (a : Y) :
    let _ := localTopology Y
    Continuous (root w a) := by
  let _ := localTopology Y
  refine WithSeminorms.continuous_normedSpace_dom (Space Y) (local_withSeminorms Y) (root w a) ?_
  intro p
  obtain ⟨D,hD,h⟩ := box_probes (Y := Y) w p
  refine ⟨⟨D * sourceCost w 0,mul_nonneg hD (Radial.sourceCost_pos w 0).le⟩,fun q => ?_⟩
  change gauge p (root w a q) ≤ D * sourceCost w 0 * ‖q‖
  rw [mul_assoc]
  exact gauge_le _ _ (mul_nonneg hD (density_box w a q).nonneg) (h (density_box w a q))

def Represents (w : Weight) (a : Y) (V : A ⊗[ℝ] ↥(localized Y)) (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, ∃ r C : ℝ, w.value^2*r < 1 ∧
    Projection.Decay r C (coefficient l V).val ∧
    Projection.bracket w a (coefficient l V).val = coefficient l q

end UniqueCFT.Report.Arc
end
