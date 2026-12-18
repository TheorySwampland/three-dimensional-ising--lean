module

public import StressTensor.Mirror.Stage
public import StressTensor.Mirror.Cone

/-! Work on the realization supplied by the caller. For any fixed small
positive physical radius, the same weakly selected input determines the
norm limits of the predictions at every larger radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open KernelScale (space)
open Shear (cube)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ s t δ : ℝ} {u : ℕ → Ambient ν} {x : Lp ℝ 2 μ.toMeasure} {k : Frame}
    {w : ℝ → Lp ℝ 2 μ.toMeasure} {P : Lp ℝ 2 μ.toMeasure → Prop}

theorem layer_limit (r : Realization ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hr : 0 < s) (hu : ∀ j, u j ∈ unitRim ν k (s / a j)) (hw : WeakReading r u x) :
    x ∈ space μ (Metric.ball (0 : Point 2) (2*s)) ∧
    ∀ t : ℝ, s < t → Tendsto (fun j => lifted r j (Q ν (t/a j) (u j)))
      atTop (𝓝 (bulkMap μ (cube t x))) := by
  have h : ∀ j, OnRim ν k (s / a j) (u j) := fun j => (hu j).1
  unfold OnRim at h
  choose F hF _ he using h
  have hb : ∀ᶠ j in atTop, ‖lifted r j (u j)‖ ≤ 1 :=
    Eventually.of_forall fun j => ((lifted r j).norm_map _).trans_le (hu j).2
  have hl {m : ℝ} (hm : s < m) : ∀ᶠ j in atTop,
      lifted r j (u j) ∈ spinSpace (r.measure j) (Kernel.inner a (fun _ => 0) m j) := by
    filter_upwards [Kernel.surface_subset r.limit.1 (fun _ => 0) hr hm] with j hj
    exact Kernel.lift_mem r j ((hF j).mono hj) (he j)
  have hc := Kernel.cubic r hs
  have hz := Kernel.zero_center a
  refine ⟨Kernel.localization r (hc.inside hz (mul_pos zero_lt_two hr)) hw hb
    (hl (by linarith)), ?_⟩
  intro t ht
  obtain ⟨m, hm, hm'⟩ := exists_between ht
  have hl' := hc.shell hz (hr.trans hm) hm' hw hb (hl hm)
  simp only [dist_zero_right] at hl'
  exact hl'.congr fun j => Kernel.lift_Q r j (t/a j) (hF j) (he j)

/-- Explicit total error for the common coefficient picked at radius one. -/
def expense (w : ℝ → Lp ℝ 2 μ.toMeasure) (δ t : ℝ) :=
  (4 / t) ^ (3 + δ) + 4 ^ (3 + δ) * (‖w t‖ / ‖w 1‖)

theorem ProfileLine.defect_le (h : ProfileLine P δ w) (hs : 0 < s)
    (hx : x ∈ space μ (Metric.ball (0 : Point 2) (2*s))) (hc : P x) (hn : ‖x‖ ≤ 1)
    (h₁ : 4*s ≤ 1) (ht : 4*s ≤ t) :
    defect (w 1) (w t) (cube 1 x) (cube t x) ≤ expense w δ t * s^(3+δ) := by
  obtain ⟨c, _, he⟩ := h.estimate (2*s) (mul_pos zero_lt_two hs) x hx hc
  rw [show (2:ℝ)*(2*s) = 4*s by ring] at he
  have ht' : 0 < t := (by positivity : 0 < 4*s).trans_le ht
  have hsmall (R : ℝ) (hR : 4*s ≤ R) :
      ‖cube R x - c • w R‖ ≤ (4/R)^(3+δ) * s^(3+δ) := by
    have hp : 0 < R := (by positivity : 0 < 4*s).trans_le hR
    refine ((he R hR).trans (mul_le_of_le_one_right (by positivity) hn)).trans_eq ?_
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) hs.le]
  refine (defect_error (h.positive one_pos) _ _ _ c).trans ?_
  refine (add_le_add (hsmall t ht)
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hsmall 1 h₁) (norm_nonneg _)) (norm_nonneg _))).trans_eq ?_
  rw [expense, div_one]
  ring

end StressTensor.Mirror
end
