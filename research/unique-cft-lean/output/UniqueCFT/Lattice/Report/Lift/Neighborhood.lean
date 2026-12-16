module

public import UniqueCFT.Lattice.Report.Lift.Sound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A whole real neighborhood of every bounded admissible
direction remains in the class of jointly realizable readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {Δ : ℝ}

theorem Floor.perturb_limit (h : Floor K P.menu.floor) (L : Direction P i)
    (b : P.menu.A) (X : TemperedField) :
    Tendsto (fun z => (perturb K L z X).mass b) (𝓝 0) (𝓝 ((K X).mass b)) := by
  have ht : Tendsto (fun z : ℝ => (K X).mass b + z * L.val b X) (𝓝 0)
      (𝓝 ((K X).mass b)) := by
    simpa only [zero_mul,add_zero,id_eq] using
      (tendsto_id (α := ℝ) (x := 𝓝 0) |>.mul_const (L.val b X) |>.const_add ((K X).mass b))
  apply ht.congr'
  filter_upwards [h.small P.menu.pos L] with z hz
  exact (hz.mass X b).symm

theorem Floor.perturb_lower (h : Floor K P.menu.floor) (L : Direction P i) :
    ∀ᶠ z in 𝓝 (0:ℝ), Floor (perturb K L z) (3/4*P.menu.floor) := by
  obtain ⟨C,hC⟩ := L.bounded
  have ht : Tendsto (fun z : ℝ => |z| * C) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using
      (continuous_abs.continuousAt (x := (0:ℝ)) |>.tendsto).mul_const C
  have hp := P.menu.pos
  filter_upwards [h.small hp L,ht.eventually_le_const (show 0 < P.menu.floor/4 by positivity)]
    with z hz hu X b
  have hh : |z * L.val b X| ≤ P.menu.floor/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hC b X) (abs_nonneg _)).trans hu
  rw [hz.mass]
  linarith only [h X b,(abs_le.mp hh).1]

theorem Eligible.perturb (h : Eligible P i μ K) (hf : Floor K P.menu.floor) (L : Direction P i) :
    ∀ᶠ z in 𝓝 (0 : ℝ), Eligible P i μ (Lift.perturb K L z) := by
  let G := (P.menu.rule i).sensor
  let F (z : ℝ) (X : TemperedField) := (Lift.perturb K L z X).distance (G.read X)
  have ht : Tendsto (fun z => ∫ X, F z X ∂μ.toMeasure) (𝓝 0)
      (𝓝 (∫ X, (K X).distance (G.read X) ∂μ.toMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (.of_forall fun z => ?_) (.of_forall fun _ => .of_forall fun X => ?_)
      (integrable_const _) (.of_forall fun X => ?_)
    · exact (Finset.measurable_sum _ fun b _ => (((h.support.perturb L z).measurable b).sub
        (G.continuous b).measurable).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact distance_bound _ _
    exact tendsto_finsetSum _ fun b _ =>
      ((hf.perturb_limit L b X).sub_const ((G.read X).mass b)).abs
  filter_upwards [hf.perturb_lower L,ht.eventually_lt_const h.near] with z hz hnear
  exact ⟨h.support.perturb L z,hz,h.flip.perturb L z,hnear⟩

theorem Sound.perturb_realized {w : Weight} {a : P.menu.A} {D : Step P n w a} {good : ℕ → Prop}
    (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K) (hf : Floor K P.menu.floor)
    (L : Direction P D.slot) :
    ∀ᶠ z in 𝓝 (0 : ℝ), Realized P μ (perturb K L z) :=
  (hk.perturb hf L).mono fun _ hz => h.realized hz

end UniqueCFT.Report.Lift
end
