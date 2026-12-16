module

public import UniqueCFT.Geometry.ArcChart
public import UniqueCFT.Geometry.RepairElimination
public import UniqueCFT.Selection.PotentialProfile
public import UniqueCFT.Selection.PotentialTransport

/-! The two repair apertures c η and 2 c η are taken before the scale
limit. Only finitely many early entries have to be adjusted for the
geometric chart, and both experiments use the same adjustment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set UniqueCFT.Geometry.FourArc
open scoped Topology

structure RepairAperture (P : AngularProfile) where
  angle : ℕ → ℝ
  tiny : ∀ i, Tiny (angle i)
  fits : ∀ᶠ i in atTop, P.scale i ≤ 6 * angle i
  small : Tendsto angle atTop (𝓝[>] 0)

namespace RepairAperture

variable {P : AngularProfile}

def atPair (a : RepairAperture P) (ij : ℕ × ℕ) : ℝ := a.angle ij.1

theorem limit (a : RepairAperture P) : Tendsto a.atPair iteratedTail (𝓝[>] 0) :=
  a.small.comp (tendsto_fst.mono_left curry_le_prod)

theorem admissible (a : RepairAperture P) : ∀ᶠ ij in iteratedTail, P.scale ij.1 ≤ 6 * a.atPair ij :=
  (tendsto_fst.mono_left curry_le_prod).eventually a.fits

/-- Every sufficiently large multiplier gives a pair of legal charts
on the same tail, with exactly twice the opening at all indices. -/
theorem pair (P : AngularProfile) {c : ℝ} (hc : 1 ≤ c) :
    ∃ a b : RepairAperture P, a.angle =ᶠ[atTop] (fun i => c * P.scale i) ∧
      ∀ i, b.angle i = 2 * a.angle i := by
  have hl : Tendsto (fun i => c * P.scale i) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hu := (tendsto_nhdsWithin_iff.mp P.small).1.const_mul c
    rw [mul_zero] at hu
    exact ⟨hu, Eventually.of_forall fun i => mul_pos (by linarith) (P.admissible i).1⟩
  have hh : ∀ᶠ i in atTop, Tiny (c * P.scale i) ∧ Tiny (2 * (c * P.scale i)) :=
    (hl.eventually eventually_tiny).and ((double_tendsto.comp hl).eventually eventually_tiny)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hh
  let f := fun i => c * P.scale (max i m)
  have he : f =ᶠ[atTop] (fun i => c * P.scale i) := by
    filter_upwards [eventually_ge_atTop m] with i hi
    simp only [f, max_eq_left hi]
  have ho (i : ℕ) : Tiny (f i) ∧ Tiny (2 * f i) := hm _ (le_max_right _ _)
  have hw : ∀ᶠ i in atTop, P.scale i ≤ 6 * f i := by
    filter_upwards [he] with i hi
    rw [hi]
    linarith only [(P.admissible i).1, mul_le_mul_of_nonneg_right hc (P.admissible i).1.le]
  have hv := hl.congr' he.symm
  exact ⟨⟨f, fun i => (ho i).1, hw, hv⟩, ⟨fun i => 2 * f i, fun i => (ho i).2,
    hw.mono (fun i hi => by linarith only [hi, (ho i).1.pos]), double_tendsto.comp hv⟩,
    he, fun _ => rfl⟩

end RepairAperture
end UniqueCFT.Selection
end
