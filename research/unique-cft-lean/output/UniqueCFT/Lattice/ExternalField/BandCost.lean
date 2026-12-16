module

public import UniqueCFT.Analysis.OddsCost
public import UniqueCFT.Lattice.ExternalField.Band
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.Mixing.Minor

/-!
# The log cross ratio measured inside one annular band

The extreme surface configurations give the exact maximum. This
quantity depends only on fields strictly between the surfaces. It is
uniformly bounded when the radius is at most a fixed multiple of the
band width and that width exceeds a fixed lattice cutoff.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

/-- Log cross ratio of the two boundary patterns, both constant on
each surface. -/
def bandCost (D : Finset Site) (o : Site) (r R : ℕ) (g : ↥D → ℝ) : ℝ :=
  extremeLogOdds (blockWeight (coupling (graph D)) g (surface D o r) (surface D o R))

variable {D : Finset Site} (o : Site) {r R : ℕ}

theorem bandCost_nonneg (hr : r < R) (g : ↥D → ℝ) :
    0 ≤ bandCost D o r R g :=
  (blockWeight_orderedMinor _ (coupling_nonneg _) g _ _).extremeLogOdds_nonneg
    (blockWeight_pos _ _ _ _ (surface_disjoint D o hr))

theorem crossRatioBound_bandCost (hr : r < R) (g : ↥D → ℝ) :
    CrossRatioBound (blockWeight (coupling (graph D)) g (surface D o r) (surface D o R))
      (Real.exp (bandCost D o r R g)) :=
  (blockWeight_orderedMinor _ (coupling_nonneg _) g _ _).crossRatioBound_exp
    (blockWeight_pos _ _ _ _ (surface_disjoint D o hr))

/-- In particular the fields on the two bounding surfaces can be set
to zero without affecting the cost. -/
theorem bandCost_local (hr : r < R) {g f : ↥D → ℝ}
    (he : ∀ i : ↥D, r < latticeRadius (i.val - o) → latticeRadius (i.val - o) < R → g i = f i) :
    bandCost D o r R g = bandCost D o r R f := by
  have hgf := crossRatioBound_open_band hr g f he (crossRatioBound_bandCost o hr f)
  have hfg := crossRatioBound_open_band hr f g (fun i hi hj => (he i hi hj).symm)
    (crossRatioBound_bandCost o hr g)
  have hp a := blockWeight_pos (coupling (graph D)) a _ _ (surface_disjoint D o hr)
  exact le_antisymm ((hgf.extremeLogOdds_le (hp g)).trans_eq (Real.log_exp _))
    ((hfg.extremeLogOdds_le (hp f)).trans_eq (Real.log_exp _))

/-- Uniform upper bound with only a fixed ratio of inner radius to
width. No assumption on the side of the outer domain is needed. -/
theorem exists_bandCost_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (L : ℝ), 1 ≤ b ∧ 0 ≤ L ∧
      ∀ (D : Finset Site) (o : Site) (r R : ℕ), b ≤ R - r → r ≤ k * (R - r) →
      ∀ g : ↥D → ℝ, bandCost D o r R g ≤ L := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, Real.log C, hb, Real.log_nonneg hC, ?_⟩
  intro D o r R hwidth hsize g
  have hr : r < R := by omega
  have hc := h D o (R - r) hwidth (surface D o r) (surface D o R)
    (fun _ hi => (mem_surface.mp hi).trans_le hsize)
  have hsep : ∀ i ∈ surface D o r, ∀ j ∈ surface D o R,
      R - r ≤ latticeRadius (j.val - i.val) := by
    intro i hi j hj
    have hd := radius_triangle j.val i.val o
    rw [mem_surface.mp hi, mem_surface.mp hj] at hd
    omega
  exact (hc hsep g).extremeLogOdds_le (blockWeight_pos _ _ _ _ (surface_disjoint D o hr))

end UniqueCFT.Mixing
end
