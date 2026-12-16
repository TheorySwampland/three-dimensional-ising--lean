module

public import UniqueCFT.Lattice.Inner.Polygon.Crown
public import UniqueCFT.Entropy.Inner.Polygon.Arc

/-! Concrete trials on rounded regular 2n-gons. Their inradius and side
length vary with the log radius and label. A single probability law on
the fixed label interval suffices for the two geometric estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

variable {v ρ : ℝ} {n : ℕ}

/-- A label in the fixed averaging interval sets the ratio of the
rounded inradius to n times the relative extension. -/
structure PolygonLabels where
  law : ProbabilityMeasure ℝ
  support : ∀ᵐ x ∂law.toMeasure, x ∈ Icc (1/16:ℝ) (1/12)

def sampledSide (n : ℕ) (v t x : ℝ) := side n (radius n v x (exp t)) (exp t)

def sampledBody (n : ℕ) (v t x : ℝ) := rounded n (sampledSide n v t x) (exp t)

theorem sampledSide_bounds (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (t : ℝ) {x : ℝ} (hx : x ∈ Icc (1/16:ℝ) (1/12)) :
    v * exp t / 16 ≤ sampledSide n v t x ∧ sampledSide n v t x ≤ v * exp t :=
  side_bounds hn hv hl hx (exp_pos _)

/-- The order threshold is a fixed numerical choice. -/
def regularTrial (μ : PolygonLabels) (hn : 256 ≤ n) (hv : 0 < v)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) : CapTrial v where
  labels := μ.law
  body := sampledBody n v
  length := sampledSide n v
  valid := by
    filter_upwards [μ.support] with x hx
    intro t
    have hs := sampledSide_bounds hn hv hl t hx
    have hp := (show 0 ≤ v * exp t / 16 by positivity).trans hs.1
    exact ⟨open_rounded _ _ _, ⟨hp, hs.2⟩, tube_subset_rounded (by omega) hp _⟩

theorem common_turn (hρ : ρ ≤ π/2)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (ρ/(n:ℝ))) : θ ∈ Icc 0 (turn n) := by
  refine ⟨hθ.1.le,hθ.2.le.trans ?_⟩
  exact div_le_div_of_nonneg_right (hρ.trans (half_le_self pi_pos.le)) (Nat.cast_nonneg _)

theorem trial_common_arc (μ : PolygonLabels) (hn : 256 ≤ n) (hv : 0 < v)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hρ : ρ ≤ π/2) :
    ∀ᵐ x ∂μ.law.toMeasure, ∀ t, ∀ θ ∈ Ioo 0 (ρ/(n:ℝ)),
      capPoint (exp t) 0 θ ∈ frontier (sampledBody n v t x) ∧
      capPoint (exp t) 0 θ ∉ leftReach (sampledBody n v t x) := by
  filter_upwards [μ.support] with x hx
  intro t θ hθ
  have hs := (sampledSide_bounds hn hv hl t hx).1
  exact ⟨capPoint_frontier (by omega)
    ((show 0 ≤ v * exp t / 16 by positivity).trans hs) (exp_pos _) (common_turn hρ hθ),
    capPoint_outside_reach (by omega) (common_turn hρ hθ) _ _⟩

/-- Root-cost estimates specialized to the regular polygon family.
These use a fixed label distribution across all orders. -/
def RegularBounds (ν : CriticalState) (μ : PolygonLabels) (α p γ A K ρ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v : ℝ, ∀ hv : v ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, n₀ ≤ n →
    ∀ hn : 256 ≤ n, ∀ hl : v ^ (-(8:ℝ)) ≤ (n:ℝ),
    let T := regularTrial μ hn hv.1 hl
    ∀ t, Integrable (T.edge ν (ρ/n) t) (T.law α) ∧
      Integrable (T.seam ν (ρ/n) t) (T.law α) ∧
      (∫ p, T.edge ν (ρ/n) t p ∂T.law α) ≤
        K * (n:ℝ) ^ (-(1/2:ℝ)) * (1 + polygonMoment ν α γ t + baseReading ν α p t) ∧
      (∫ p, T.seam ν (ρ/n) t p ∂T.law α) ≤
        K * (n:ℝ) ^ A * (1 + armReading ν α 1 t)

variable {ν : CriticalState} {μ : PolygonLabels} {α p γ A K C η : ℝ} {n₀ : ℕ}

theorem RegularBounds.crown (h : RegularBounds ν μ α p γ A K ρ n₀) :
    CrownBounds ν α p γ A K ρ (max n₀ 256) := by
  intro u hu m hm hl
  obtain ⟨hm₀,hm'⟩ := max_le_iff.mp hm
  exact ⟨regularTrial μ hm' hu.1 hl,h u hu m hm₀ hm' hl⟩

theorem RegularBounds.bounds (h : RegularBounds ν μ α p γ A K ρ n₀)
    (hr : PolygonRange α p γ A K ρ) (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L :=
  h.crown.bounds hr hρ hc

end UniqueCFT.Selection.FiniteArm
end
