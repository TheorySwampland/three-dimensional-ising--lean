module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cut on a null plane

In the metric dt² − dz² − dx², coordinates are (q,x,v) with q = z − t
and v = z + t. We take the interior after imposing every inequality.
This also covers profiles with positive quadratic growth at infinity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

/-- Two light coordinates with the transverse coordinate between them. -/
abbrev Point := ℝ × ℝ × ℝ

def ofSpaceTime (t z x : ℝ) : Point := (z - t, x, z + t)

def reflect (p : Point) : Point := (-p.1, p.2.1, -p.2.2)

def spacelike (p r : Point) : Prop :=
  0 < (p.1 - r.1) * (p.2.2 - r.2.2) + (p.2.1 - r.2.1)^2

theorem spacelike_iff (t z x t' z' x' : ℝ) :
    spacelike (ofSpaceTime t z x) (ofSpaceTime t' z' x') ↔
      (t - t')^2 < (z - z')^2 + (x - x')^2 := by
  simp only [spacelike, ofSpaceTime]
  constructor <;> intro h <;> linarith

/-- The parabola of null cuts seen from a single point. -/
def cover (p : Point) (y : ℝ) := p.2.2 + (p.2.1 - y)^2 / p.1

def raw (f : ℝ → ℝ) : Set Point := {p | 0 < p.1 ∧ f ≤ cover p}

def region (f : ℝ → ℝ) : Set Point := interior (raw f)

def opposite (f : ℝ → ℝ) : Set Point := reflect ⁻¹' region (-f)

theorem region_anti {f g : ℝ → ℝ} (h : f ≤ g) : region g ⊆ region f :=
  interior_mono (fun _ hp => ⟨hp.1, le_trans h hp.2⟩)

theorem isOpen_region (f : ℝ → ℝ) : IsOpen (region f) := isOpen_interior

theorem isOpen_opposite (f : ℝ → ℝ) : IsOpen (opposite f) := by
  apply (isOpen_region (-f)).preimage
  exact continuous_fst.neg.prodMk
    ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).neg)

theorem pos_of_mem {f : ℝ → ℝ} {p : Point} (hp : p ∈ region f) : 0 < p.1 :=
  (show p ∈ raw f from interior_subset hp).1

theorem le_cover {f : ℝ → ℝ} {p : Point} (hp : p ∈ region f) : f ≤ cover p :=
  (show p ∈ raw f from interior_subset hp).2

/-- A point inside the wedge remains inside after a short move to the past. -/
theorem earlier {f : ℝ → ℝ} {p : Point} (hp : p ∈ region f) :
    ∃ d : ℝ, 0 < d ∧ (p.1 + d, p.2.1, p.2.2 - d) ∈ region f := by
  have h : Continuous fun d : ℝ => (p.1 + d, p.2.1, p.2.2 - d) :=
    (continuous_const.add continuous_id).prodMk
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have h0 : (p.1 + (0 : ℝ), p.2.1, p.2.2 - 0) ∈ region f := by simpa using hp
  have he := h.continuousAt.eventually ((isOpen_region f).eventually_mem h0)
  exact (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ (p.1 + d, p.2.1, p.2.2 - d) ∈ region f).exists

theorem lt_cover {f : ℝ → ℝ} {p : Point} (hp : p ∈ region f) (y : ℝ) :
    f y < cover p y := by
  obtain ⟨d, hd, he⟩ := earlier hp
  have h := le_cover he y
  dsimp [cover] at h ⊢
  have hq := pos_of_mem hp
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg (p.2.1 - y)) hq (le_add_of_nonneg_right hd.le)
  linarith

/-- The two light rays meet at their weighted transverse coordinate. -/
theorem crossing {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (x y : ℝ) :
    let z := (r * x + q * y) / (q + r)
    (x - z)^2 / q + (y - z)^2 / r = (x - y)^2 / (q + r) := by
  dsimp
  field_simp
  ring

theorem spacelike_opposite {f : ℝ → ℝ} {p r : Point}
    (hp : p ∈ region f) (hr : r ∈ opposite f) : spacelike p r := by
  change reflect r ∈ region (-f) at hr
  have hq := pos_of_mem hp
  have hw : 0 < -r.1 := pos_of_mem hr
  let y := ((-r.1) * p.2.1 + p.1 * r.2.1) / (p.1 + -r.1)
  have h := lt_cover hp y
  have k := lt_cover hr y
  have he : (p.2.1 - y)^2 / p.1 + (r.2.1 - y)^2 / (-r.1) =
      (p.2.1 - r.2.1)^2 / (p.1 + -r.1) := crossing hq hw _ _
  dsimp only [cover, reflect, Pi.neg_apply] at h k
  have hv : r.2.2 - p.2.2 < (p.2.1 - r.2.1)^2 / (p.1 + -r.1) := by
    rw [← he]
    linarith
  have hh := (lt_div_iff₀ (add_pos hq hw)).mp hv
  unfold spacelike
  linarith

end UniqueCFT.Geometry.Wedge
end
