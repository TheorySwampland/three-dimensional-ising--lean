module

public import UniqueCFT.Lattice.Report.ReverseExpectation
public import UniqueCFT.Lattice.Report.Projection.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Homogeneous radial bounds and their transfer through one actual
reverse step. The estimate also covers the zero observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

structure BoxBound {A : Type} (w : Weight) (C : ℝ) (f : (Site → A) → ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ x, |f x| ≤ C
  localize : ∀ m : ℕ, ∀ x y, (∀ j ∈ box m, x j = y j) → |f x - f y| ≤ C * w.value⁻¹ ^ m

variable {A : Type} {w : Weight} {C : ℝ} {f : (Site → A) → ℝ}

theorem BoxBound.normalize (hf : BoxBound w C f) :
    BoxUnit w (fun z => f z / C) := by
  rcases hf.nonneg.eq_or_lt with he | hp
  · subst C
    have hh := w.pos
    constructor
    · simp
    · intro m x y h
      simp only [div_zero,sub_zero,abs_zero]
      positivity
  constructor
  · intro x
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hf.size _
  · intro m x y h
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm _ C]
    exact hf.localize m x y h

theorem BoxBound.scale (hf : BoxBound w C f) (x) : C * (f x / C) = f x := by
  rcases hf.nonneg.eq_or_lt with he | hp
  · rw [← he,zero_mul]
    exact (abs_nonpos_iff.mp ((hf.size x).trans he.ge)).symm
  exact mul_div_cancel₀ _ hp.ne'

namespace Allowed.Follows

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} {f : (Site → P.menu.A) → ℝ}
    (h : W.Follows V hn t) (a : P.menu.A) (hf : BoxBound w C f)

include h hf in
theorem scaled_limit (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (box m) x f) atTop
      (𝓝 (C * W.reverse hn t V.slot a (fun z => f z / C) x)) := by
  refine ((h.reverse_limit a hf.normalize x).const_mul C).congr fun m => ?_
  unfold Allowed.back
  dsimp only
  rw [← Law.mean_const_mul]
  exact congrArg (Law.mean _) (funext fun _ => hf.scale _)

include h hf in
theorem bound_limit (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (box m) x f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) :=
  tendsto_nhds_limUnder ⟨_,h.scaled_limit a hf x⟩

include h hf in
theorem reverse_bound (x : Site → P.menu.A) :
    |W.reverse hn t V.slot a f x| ≤ C :=
  le_of_tendsto ((h.bound_limit a hf x).abs)
    (.of_forall fun _ => Law.abs_mean_bound _ fun _ => hf.size _)

include h hf in
theorem reverse_scale (x : Site → P.menu.A) :
    W.reverse hn t V.slot a f x = C * W.reverse hn t V.slot a (fun z => f z / C) x :=
  tendsto_nhds_unique (h.bound_limit a hf x) (h.scaled_limit a hf x)

end Allowed.Follows
end UniqueCFT.Report
end
