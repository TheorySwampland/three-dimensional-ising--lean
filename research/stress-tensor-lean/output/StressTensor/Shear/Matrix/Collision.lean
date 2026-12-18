module

public import StressTensor.Shear.Matrix.Collapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-point collision is a single radial matrix element against
a fixed functional. Replacing its state by the vacuum removes both
insertions without changing the original matrix normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y m : Space μ} {z u : Point 2}

theorem shifted_ne (z : Point 2) (hr : 0 < r) (hu : 0 < radius u) :
    z + r • u ≠ z := by
  intro h
  have hz := congrArg (fun v => radius (v-z)) h
  rw [add_sub_cancel_left,radius_scale hr,sub_self,show radius (0:Point 2) = 0 by simp [radius]] at hz
  exact (mul_pos hr hu).ne' hz

theorem collision (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (l : List (Point 2)) (hz : z ≠ 0) (hz' : z ∉ l) :
    ∃ b : ℝ, 0 < b ∧ ∃ H : Space μ →L[ℝ] ℝ,
      H (vacuum μ) = matrix hμ hcf.1 x y m l ∧
      ∀ u : Point 2, 0 < radius u → radius u < 2 → ∀ r : ℝ, 0 < r → 4*r ≤ b →
        r^(2*Δ) * matrix hμ hcf.1 x y m ((z+r • u)::z::l) =
          H (S hcf.1 (-Real.log (4*r/b)) (pair hμ hcf.1 m u)) := by
  have hd : Disjoint (insert 0 l.toFinset) ({z} : Finset (Point 2)) := by
    simp [hz,hz']
  obtain ⟨b,F,h⟩ := context hμ hcf hx hy hm hd
  refine ⟨b,h.pos,read hμ hcf.1 z b F,?_,?_⟩
  · rw [read_vacuum,h.empty]
  intro u hu hu' r hr hb
  let s := radius u / 4
  have hs : 0 < s := by unfold s; linarith
  have he : s+s ≤ radius u := by unfold s; linarith
  have hv := h.eval _ (pair_placed hu hu' hr hb hs he z)
  simp [shifted_ne z hr hu] at hv
  rw [hv,← mapped_cluster hμ hcf hm hu' hr hb hs he (h.away z (Finset.mem_singleton_self _))]
  refine congrArg (r^(2*Δ) * ·) ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae (point_bounded hμ hcf.1 hm z (r*s))
    (point hμ hcf.1 m (z+r • u) (r*s))] with ω hw
  rw [Real.inner_apply,hw]
  ring

end StressTensor.Shear.Element
end
