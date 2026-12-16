module

public import UniqueCFT.Entropy.Pressure.Mixed
import Mathlib.Tactic.Linarith

/-!
# From the two endpoint bounds to all mixed differences

For each short step it suffices to compare with another step starting
after the first one has ended. A telescoping partition shifts the second
initial point by just one substep. Its removal uses continuity at zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Set Filter Topology
open scoped ENNReal

variable {J : Profile → ℝ} {p : Profile → Profile → ℝ≥0∞} {f g h : Profile}

theorem Direction.nsmul (hf : Direction f) (n : ℕ) : Direction (n • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact hf.scale (Nat.cast_nonneg n)

/-- The upper and lower chord bounds use the same monotone pressure. -/
structure Bracket (J : Profile → ℝ) (p : Profile → Profile → ℝ≥0∞) : Prop where
  nested : ∀ {g h f}, Direction g → Direction h → Direction f → g ≤ h → p h f ≤ p g f
  bound : ∀ {g f s}, Direction g → Direction f → 0 < s →
    p (g+s • f) f ≤ secantRate J g f s ∧ secantRate J g f s ≤ p g f

/-- A comparison only for successive, ordered changes. -/
def Ordered (J : Profile → ℝ) : Prop :=
  ∀ {g h f}, Direction g → Direction h → Direction f → g+f ≤ h →
    J h-J (h+f) ≤ J g-J (g+f)

theorem Bracket.ordered (v : Bracket J p)
    (ha : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g) : Ordered J := by
  intro g h f hg hh hf hgh
  have hlo := (v.bound hg hf one_pos).1
  have hhi := (v.bound hh hf one_pos).2
  simp only [secantRate, one_smul, div_one] at hlo hhi
  have hn := sub_nonneg.mpr (ha hg (hg.add hf) (le_add_of_nonneg_right hf.nonneg))
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp
    ((hhi.trans (v.nested (hg.add hf) hh hf hgh)).trans hlo)

namespace Ordered

variable (v : Ordered J)

include v

theorem steps (hg : Direction g) (hh : Direction h) (hf : Direction f) (hgh : g ≤ h)
    (n : ℕ) : J (h+f)-J (h+f+n • f) ≤ J g-J (g+n • f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := v (hg.add (hf.nsmul n)) ((hh.add hf).add (hf.nsmul n)) hf
      (show g+n • f+f ≤ h+f+n • f by
        rw [add_right_comm]
        exact add_le_add_left (add_le_add_left hgh f) _)
    rw [succ_nsmul, ← add_assoc, ← add_assoc]
    linarith only [he,ih]

theorem mixed
    (ha : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g)
    (hc : ∀ {g f}, Direction g → Direction f →
      ContinuousOn (fun s : ℝ => J (g+s • f)) (Ici 0)) :
    Mixed J where
  anti := ha
  continuous := hc
  loss_le {g h f} hg hh hf hgh := by
    have ht := (hc hh hf 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simp only [zero_smul, add_zero] at ht
    have hs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    apply le_of_tendsto ((ht.comp hs).sub_const (J (h+f)))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
    have hd := hf.scale (inv_nonneg.mpr hn'.le)
    have he := v.steps hg hh hd hgh n
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul,
      add_right_comm h] at he
    have hx := ha (hh.add hf) ((hh.add hf).add hd) (le_add_of_nonneg_right hd.nonneg)
    exact (sub_le_sub_left hx _).trans he

end Ordered

theorem Bracket.regular (v : Bracket J p)
    (ha : ∀ {g h}, Direction g → Direction h → g ≤ h → J h ≤ J g)
    (hc : ∀ {g f}, Direction g → Direction f →
      ContinuousOn (fun s : ℝ => J (g+s • f)) (Ici 0)) :
    Regular J :=
  (Ordered.mixed (Bracket.ordered v ha) ha hc).regular

end UniqueCFT.Entropy.Pressure
end
