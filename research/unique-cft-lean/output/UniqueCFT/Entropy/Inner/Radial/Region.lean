module

public import UniqueCFT.Geometry.Polygon.RadialSupport
public import UniqueCFT.Entropy.Inner.Radial.Chart
public import UniqueCFT.Entropy.Inner.Radial.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The layer removed when the rounding radius increases at fixed
inradius. Each of the 2n arcs stays inside all earlier polygons and
belongs to the boundary at its own radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Set Real Metric Geometry Geometry.Polygon

variable {n : ℕ} {q s t r θ φ : ℝ} {z : ℂ}

def radialSupport (n : ℕ) (q r θ : ℝ) := support θ (radialVertex n q r) + r

theorem radialSupport_sub (n : ℕ) (q s r θ : ℝ) :
    radialSupport n q s θ - radialSupport n q r θ = (r-s) * radialWeight n θ := by
  simp only [radialSupport, support_apply, radialVertex, radialWeight]
  ring

theorem radialSupport_anti (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n)) (q : ℝ) (hs : s ≤ r) :
    radialSupport n q r θ ≤ radialSupport n q s θ :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hs) (radialWeight_nonneg hn hθ)).trans_eq
    (radialSupport_sub n q s r θ).symm)

theorem radialSupport_strict (hn : 2 ≤ n) (hθ : θ ∈ Ioo 0 (turn n)) (q : ℝ) (hs : s < r) :
    radialSupport n q r θ < radialSupport n q s θ :=
  sub_pos.mp ((mul_pos (sub_pos.mpr hs) (radialWeight_pos hn hθ)).trans_eq
    (radialSupport_sub n q s r θ).symm)

theorem radialSupport_interior (hn : 2 ≤ n) (hθ : θ ∈ Icc 0 (turn n))
    (h : radialSupport n q r θ < radialSupport n q s θ) : θ ∈ Ioo 0 (turn n) := by
  have hp := sub_pos.mpr h
  rw [radialSupport_sub] at hp
  have hz : radialWeight n 0 = 0 := by simp [radialWeight]
  refine ⟨lt_of_le_of_ne hθ.1 ?_,lt_of_le_of_ne hθ.2 ?_⟩
  · rintro rfl
    simp [hz] at hp
  · intro he
    rw [he, ← sub_zero (turn n), radialWeight_reflect hn, hz, mul_zero] at hp
    exact lt_irrefl _ hp

theorem centered_antitone (hn : 2 ≤ n) (hs : 0 < s) (hr : s ≤ r) (hq : r ≤ q) :
    centered n q r ⊆ centered n q s := by
  intro z hz
  refine (centered_iff_support hn hs (hr.trans hq)).mpr fun k θ hθ => ?_
  exact (centered_support hn hθ hz k.val).trans_le (radialSupport_anti hn hθ q hr)

def spun (n : ℕ) (k : ℕ) (q r θ : ℝ) :=
  rotation (cycle n ^ k) (radialChart n q (r,θ))

theorem support_spun (n k : ℕ) (q r θ : ℝ) :
    support (θ + k * turn n) (spun n k q r θ) = radialSupport n q r θ := by
  rw [spun, rotation_apply, support_turn, radialChart_eq, map_add, support_normal,radialSupport]

theorem spun_outside (hn : 2 ≤ n) (k : ℕ) (hθ : θ ∈ Icc 0 (turn n)) (q r : ℝ) :
    spun n k q r θ ∉ centered n q r := by
  intro hz
  exact (centered_support hn hθ hz k).ne (support_spun n k q r θ)

theorem support_turned_normal (n k : ℕ) (φ θ u : ℝ) :
    support φ (rotation (cycle n ^ k) (asComplex (u • normal θ))) =
      u * cos (φ - (θ + k * turn n)) := by
  rw [rotation_apply]
  have he := support_turn n k (φ - k * turn n) (asComplex (u • normal θ))
  rw [sub_add_cancel] at he
  rw [he,show φ - (θ + k * turn n) = φ - k * turn n - θ by ring, cos_sub]
  simp only [support_apply, asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal]
  ring

theorem support_turned_vertex (hn : 2 ≤ n) (k j : ℕ) (hr : 0 < r) (hq : r ≤ q)
    (hφ : φ ∈ Icc 0 (turn n)) :
    support (φ + j * turn n) (rotation (cycle n ^ k) (radialVertex n q r)) ≤
      support φ (radialVertex n q r) := by
  let a := φ + j * turn n
  let v := radialVertex n q r
  let y := support a (rotation (cycle n ^ k) v)
  by_contra! h
  let u := max 0 (support φ v + r - y)
  have h₀ : 0 ≤ u := le_max_left _ _
  have hu : u < r := max_lt hr (by unfold y a v; linarith only [h])
  let θ := a - k * turn n
  let b := asComplex (u • normal θ)
  have hb : ‖b‖ = u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) h₀, Complex.sq_norm]
    change square (u • normal θ) = u^2
    rw [square_smul,square_normal,mul_one]
  have hw : v + b ∈ centered n q r := by
    change v + b - v ∈ rounded n _ r
    rw [add_sub_cancel_left]
    apply ball_subset (show 0 < n by omega) (side_nonneg hn hq)
    rwa [mem_ball,dist_zero_right,hb]
  have hm : rotation (cycle n ^ k) (v + b) ∈ centered n q r :=
    (mem_centered_turn hn _ _ _ k).mpr hw
  have hh := centered_support hn hφ hm j
  have ht : support a (rotation (cycle n ^ k) b) = u := by
    rw [support_turned_normal,show θ + k * turn n = a by unfold θ; rw [sub_add_cancel],
      sub_self,cos_zero,mul_one]
  change support a _ < support φ v + r at hh
  rw [map_add,map_add,ht] at hh
  change y + u < _ at hh
  exact (sub_le_iff_le_add'.mp (le_max_right 0 (support φ v + r - y))).not_gt hh

theorem spun_support_bound (hn : 2 ≤ n) (k j : ℕ) (hr : 0 < r) (hq : r ≤ q)
    (θ : ℝ) (hφ : φ ∈ Icc 0 (turn n)) :
    support (φ + j * turn n) (spun n k q r θ) ≤
      support φ (radialVertex n q r) + r * cos ((φ + j * turn n) - (θ + k * turn n)) := by
  rw [spun,radialChart_eq,map_add,map_add,support_turned_normal]
  exact add_le_add_left (support_turned_vertex hn k j hr hq hφ) _

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
