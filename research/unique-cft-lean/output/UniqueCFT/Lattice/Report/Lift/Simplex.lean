module

public import UniqueCFT.Lattice.Report.Lift.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A continuous retraction onto a positive probability simplex.
All input coordinates are handled identically, so the construction
commutes with every permutation of the letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D Coupling
open scoped Topology Classical

namespace Simplex

variable {A : Type} [Fintype A] {r : ℝ}

def weight (r : ℝ) (v : A → ℝ) (b : A) := max (r/4) (v b - r/2)

def reserve (A : Type) [Fintype A] (r : ℝ) := 1 - ∑ _ : A, r/2

theorem weight_eq {p : Law A} (h : ∀ b, 3/4*r ≤ p.mass b) (b : A) :
    weight r p.mass b = p.mass b - r/2 :=
  max_eq_right (by linarith only [h b])

theorem sum_eq {p : Law A} (h : ∀ b, 3/4*r ≤ p.mass b) :
    (∑ b, weight r p.mass b) = reserve A r := by
  simp only [weight_eq h,Finset.sum_sub_distrib,p.total,reserve]

variable [Nonempty A]

theorem positive (hr : 0 < r) (v : A → ℝ) : 0 < ∑ b, weight r v b :=
  Finset.sum_pos (fun _ _ => lt_of_lt_of_le (show 0 < r/4 by positivity)
    (le_max_left _ _)) Finset.univ_nonempty

def project (hr : 0 < r) (ha : 0 < reserve A r) (v : A → ℝ) : Law A where
  mass b := r/2 + reserve A r * (weight r v b / ∑ a, weight r v a)
  positive b := add_pos (half_pos hr) (mul_pos ha (div_pos
    (lt_of_lt_of_le (show 0 < r/4 by positivity) (le_max_left _ _)) (positive hr v)))
  total := by
    have he : (∑ b, weight r v b / ∑ a, weight r v a) = 1 := by
      rw [← Finset.sum_div,div_self (positive hr v).ne']
    rw [Finset.sum_add_distrib,← Finset.mul_sum,he,mul_one,reserve]
    linarith

theorem floor (hr : 0 < r) (ha : 0 < reserve A r) (v : A → ℝ) (b : A) :
    r/2 ≤ (project hr ha v).mass b :=
  le_add_of_nonneg_right (mul_nonneg ha.le (div_nonneg
    ((show 0 ≤ r/4 by positivity).trans (le_max_left _ _)) (positive hr v).le))

theorem fixed (hr : 0 < r) (ha : 0 < reserve A r) {p : Law A}
    (h : ∀ b, 3/4*r ≤ p.mass b) (b : A) :
    (project hr ha p.mass).mass b = p.mass b := by
  simp only [project]
  rw [sum_eq h,weight_eq h]
  field_simp
  ring

theorem continuous (hr : 0 < r) (ha : 0 < reserve A r) (b : A) :
    Continuous (fun v : A → ℝ => (project hr ha v).mass b) := by
  have hc (b : A) : Continuous (fun v : A → ℝ => weight r v b) :=
    continuous_const.max ((continuous_apply b).sub continuous_const)
  exact continuous_const.add (continuous_const.mul
    ((hc b).div (continuous_finsetSum _ fun a _ => hc a) (fun v => (positive hr v).ne')))

theorem equivariant (hr : 0 < r) (ha : 0 < reserve A r) {φ : A → A}
    (hφ : Function.Involutive φ) {v w : A → ℝ} (h : ∀ b, w (φ b) = v b) (b : A) :
    (project hr ha w).mass (φ b) = (project hr ha v).mass b := by
  have he : ∑ a, weight r w a = ∑ a, weight r v a := by
    rw [← Equiv.sum_comp hφ.toPerm (weight r w)]
    exact Finset.sum_congr rfl fun a _ => by
      change weight r w (φ a) = _
      rw [weight,weight,h]
  simp only [project,he]
  rw [weight,weight,h]

end Simplex

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K : Kernel P.menu.A} {s : ℕ → ℕ}

theorem Eligible.approximate (h : Eligible P i μ K) (w : Width ν p μ s) :
    ∃ F : ℕ → Sensor P.menu.A, (∀ j, Local (F j).read (P.menu.radius i)) ∧
      (∀ j, Floor (F j).read (P.menu.floor/2)) ∧
      (∀ j, Parity (F j).read P.menu.flip) ∧
      ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => ((F j).read X).mass b) atTop
        (𝓝 ((K X).mass b)) := by
  obtain ⟨f,hc,hm,he,ht⟩ := h.symmetric w
  let _ := (K 0).nonempty
  have ha : 0 < Simplex.reserve P.menu.A P.menu.floor :=
    (Simplex.positive P.menu.pos (K 0).mass).trans_eq (Simplex.sum_eq (h.lower 0))
  let F : ℕ → Sensor P.menu.A := fun j =>
    ⟨fun X => Simplex.project P.menu.pos ha (f j X),
      fun b => (Simplex.continuous P.menu.pos ha b).comp (continuous_pi (hc j))⟩
  refine ⟨F,?_,fun j X b => Simplex.floor P.menu.pos ha (f j X) b,
    fun j X b => Simplex.equivariant P.menu.pos ha P.menu.involutive (he j X) b,?_⟩
  · let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 (P.menu.radius i))
    exact fun j b => (Simplex.continuous P.menu.pos ha b).measurable.comp
      (Measurable.of_eval (hm j))
  filter_upwards [ht] with X hx b
  have hl : Tendsto (fun j => f j X) atTop (𝓝 (K X).mass) := tendsto_pi_nhds.mpr hx
  have h' := ((Simplex.continuous P.menu.pos ha b).tendsto _).comp hl
  rw [Simplex.fixed P.menu.pos ha (h.lower X)] at h'
  exact h'

end UniqueCFT.Report.Lift
end
