module

public import UniqueCFT.Lattice.Collision.ModulusBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional one-label bounds at a fixed positive distance from other positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open QFTInfra.Foundation Mixing Contact Overlap IsingI.Harnack IsingI.BoxHit

/-- The constants needed to estimate a spin and its change under a move
within the half cube. -/
structure InteriorEstimate (ν : CriticalState) where
  γ : ℝ
  scale : Calibration ν γ 64
  A : ℝ
  arm_pos : 0 < A
  arm : CenterBound ν A
  C : ℝ
  lip_pos : 0 < C
  lip : ∀ (D : Finset Site) (o y : Site) (t : ℕ), 0 < t → translate o (box t) ⊆ D →
    latticeRadius (y - o) ≤ t / 2 → SameParity o y → ∀ σ,
      |predict D o t (spinAt D o) σ - predict D o t (spinAt D y) σ| ≤
        C * Real.sqrt (density ν t) * (latticeRadius (y - o) : ℝ) / t

theorem interiorEstimate_exists (ν : CriticalState) : Nonempty (InteriorEstimate ν) := by
  obtain ⟨α, γ, U, hα, hγ, _, hU, hs, _⟩ := sliding_and_dose ν
  obtain ⟨q⟩ := calibration_of_sliding (show 0 < γ by linarith)
    (by norm_num : (1 : ℝ) ≤ 64) hU (fun s R hs' hR => (hs s R hs' hR).1)
  obtain ⟨A, hA, ha, _⟩ := exists_project_bound ν
  obtain ⟨C, hC, hc⟩ := exists_grid_lipschitz ν
  refine ⟨γ, q, A, hA, ha, C, hC, ?_⟩
  intro D o y t ht hD hy hpar σ
  have ho : latticeRadius (o - o) ≤ t / 2 := by simp [latticeRadius]
  have hoi : o ∈ D := hD (mem_cube.mpr (ho.trans (Nat.div_le_self _ _)))
  have hyi : y ∈ D := hD (mem_cube.mpr (hy.trans (Nat.div_le_self _ _)))
  rw [← predict_sub]
  apply project_bound_of_field
  intro h hh
  have hl := hc D o t ht hD h hh ⟨o, hoi⟩ ⟨y, hyi⟩ ho hy hpar
  rw [DSS.average_sub, funext (spinAt_mem hoi), funext (spinAt_mem hyi), radius_symm y o]
  exact hl

variable {D : Finset Site} {R w r : ℝ} {V : Set (Point 2)} {p : Test D}
    {ν : CriticalState} {t n : ℕ} {x y : Fin n → Point 2}

theorem even_parity (R : ℝ) (x y : Point 2) : SameParity (evenSite R x) (evenSite R y) := by
  intro i
  simp [evenSite]

/-- The normalized spin as a function of the configuration. -/
def read (ν : CriticalState) (D : Finset Site) (R : ℝ) (z : Point 2) : Test D :=
  fun σ => field ν D R σ z

theorem Resolution.full (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (i : Fin n) : translate (evenSite R (x i)) (box t) ⊆ D :=
  fun j hj => hp.full j (h.contained hr hx i _ (mem_cube.mp hj))

theorem Resolution.short (h : Resolution R w t) (hxy : dist x y ≤ w / 256) :
    dist x y + 2 / R ≤ 1 := by
  have he : 2 / R ≤ w / 256 := by rw [div_le_iff₀ h.positive]; linarith [h.fine]
  linarith [h.small]

namespace InteriorEstimate

variable (c : InteriorEstimate ν)

/-- Uniform constant per separated label. -/
def base (w : ℝ) : ℝ :=
  (c.A + c.C * (64 / w)) * (c.scale.K * w ^ (-c.γ))

theorem base_pos (hw : 0 < w) : 0 < c.base w := by
  have ha := c.arm_pos
  have hc := c.lip_pos
  have hk := c.scale.pos
  unfold base
  positivity

theorem center (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (i : Fin n) (σ : ↥D → Bool) :
    |predict D (evenSite R (x i)) t (read ν D R (x i)) σ| ≤
      c.A * (c.scale.K * w ^ (-c.γ)) := by
  have hu := unit_pos ν R
  change |predict D _ t (fun τ => unit ν R * spinAt D (evenSite R (x i)) τ) σ| ≤ _
  rw [predict_scale, abs_mul, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left (c.arm (h.full hp hr hx i) h.fits.pos σ) hu.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (c.scale.arm h.fits) c.arm_pos.le

theorem change (h : Resolution R w t) (hp : LocalLaw D R V p) (hr : w ≤ r)
    (hx : x ∈ interior V n r) (hxy : dist x y ≤ w / 256) (i : Fin n) (σ : ↥D → Bool) :
    |predict D (evenSite R (x i)) t (read ν D R (x i)) σ -
      predict D (evenSite R (x i)) t (read ν D R (y i)) σ| ≤
      c.C * (64 / w) * (c.scale.K * w ^ (-c.γ)) * (dist x y + 2 / R) := by
  let o := evenSite R (x i)
  let z := evenSite R (y i)
  have hu := unit_pos ν R
  have hc := c.lip_pos
  have hw := h.pos
  have hR := h.positive
  have hk := c.scale.pos
  change |predict D o t (fun τ => unit ν R * spinAt D o τ) σ -
    predict D o t (fun τ => unit ν R * spinAt D z τ) σ| ≤ _
  rw [predict_scale, predict_scale, ← mul_sub, abs_mul, abs_of_pos hu]
  refine (mul_le_mul_of_nonneg_left
    (c.lip D o z t h.fits.pos (h.full hp hr hx i) (h.close hxy i) (even_parity R _ _) σ)
    hu.le).trans ?_
  calc
    _ = c.C * (unit ν R * Real.sqrt (density ν t)) *
        ((latticeRadius (z - o) : ℝ) / t) := by ring
    _ ≤ c.C * (c.scale.K * w ^ (-c.γ)) * (64 / w * (dist x y + 2 / R)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (c.scale.arm h.fits) hc.le)
        (h.gap x y i) (by positivity) (by positivity)
    _ = _ := by ring

end InteriorEstimate
end UniqueCFT.Lattice.Collision
end
