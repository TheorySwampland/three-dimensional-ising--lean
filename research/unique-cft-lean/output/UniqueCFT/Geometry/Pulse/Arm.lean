module

public import UniqueCFT.Geometry.Pulse.Frame
public import UniqueCFT.Geometry.Pulse.Step

/-! The open arms of a swept disk. Projection along the first null
coordinate gives a strip bounded by the two semicircles. Within that
strip a point must be spacelike to every point on its boundary, including
both side curves. The compact parameter set does not depend on length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

/-- The first parameter is the light coordinate. The second is the
fraction of the total length. The endpoint semicircle has fraction one. -/
def boundary (R : ℝ) : Set (ℝ × ℝ) :=
  (Icc (-R) R ×ˢ {1}) ∪ (({-R, R} : Set ℝ) ×ˢ Icc 0 1)

theorem isCompact_boundary (R : ℝ) : IsCompact (boundary R) :=
  (isCompact_Icc.prod isCompact_singleton).union
    ((isCompact_singleton.insert _).prod isCompact_Icc)

theorem boundary_fraction {R : ℝ} {z : ℝ × ℝ} (hz : z ∈ boundary R) :
    z.2 ∈ Icc (0 : ℝ) 1 := by
  rcases hz with h | h
  · rw [show z.2 = 1 from h.2]
    exact right_mem_Icc.mpr zero_le_one
  · exact h.2

theorem boundary_neg {R : ℝ} {z : ℝ × ℝ} (hz : z ∈ boundary R) :
    (-z.1, z.2) ∈ boundary R := by
  rcases hz with h | h
  · exact Or.inl ⟨⟨neg_le_neg h.1.2, neg_le.mp h.1.1⟩, h.2⟩
  · refine Or.inr ⟨?_, h.2⟩
    rcases h.1 with h' | h'
    · exact Or.inr (by simp [show z.1 = -R from h'])
    · exact Or.inl (by simp [show z.1 = R from h'])

/-- Points that see the interior semicircle from its outward side. -/
def outside (R : ℝ) (right : Bool) (p : Point) : Prop :=
  |p.2.2| < R ∧ width R p.2.2 < orient right p.2.1 ∧
    ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)

/-- Boundary tests for a pair of accumulated frame coordinates.
The two functions take outward distances as arguments. -/
def rawArm (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Set Point :=
  {p | outside R right p ∧ orient right p.2.1 < width R p.2.2 + L + b L * p.2.2 ∧
    ∀ z ∈ boundary R, spacelike p (cap R right (z.2 * L) (b (z.2 * L)) (c (z.2 * L)) z.1)}

def arm (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) : Set Point :=
  interior (rawArm R L right b c)

/-- The central disk is fixed throughout refinement. -/
def disk (R : ℝ) : Set Point :=
  interior {p | |p.2.2| < R ∧ |p.2.1| < width R p.2.2 ∧
    ∀ right, ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)}

/-- Constant signed speed, started from the central disk. -/
def constantArm (R L k : ℝ) (right : Bool) : Set Point :=
  arm R L right (fun a => k*a) (fun a => k*a^2)

/-- A run of equal pulses, including their two stationary shoulders. -/
def pulseArm (R L h τ k : ℝ) (right : Bool) : Set Point :=
  arm R L right (bend h τ k) (drift h τ k)

theorem isOpen_arm (R L : ℝ) (right : Bool) (b c : ℝ → ℝ) :
    IsOpen (arm R L right b c) := isOpen_interior

theorem isOpen_disk (R : ℝ) : IsOpen (disk R) := isOpen_interior

end UniqueCFT.Geometry.Pulse
end
