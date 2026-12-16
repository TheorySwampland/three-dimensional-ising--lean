module

public import UniqueCFT.Lattice.Inner.Polygon.Trial
public import UniqueCFT.Entropy.Inner.Polygon.Measurable

/-! The two geometric inputs on the actual rounded regular polygons:
the excess horizontal derivative and the excess conditioning on the
common arc. Their averaged upper bounds suffice for the full
finite-arm transport estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

/-- Physical derivative reading in the common time and label sample. -/
def sampledDerivative (ν : CriticalState) (n : ℕ) (v t : ℝ) (p : ℝ × ℝ) :=
  let r := exp (t+p.1)
  let q := radius n v p.2 r
  r * (sideDerivative (planeEntropy ν) n q r + stripGap (planeEntropy ν) (2*q))

/-- Uniform upper bound on the averaged excess derivative. -/
def DerivativeBudget (ν : CriticalState) (μ : PolygonLabels) (α p γ K : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, n₀ ≤ n → 256 ≤ n → v ^ (-(8:ℝ)) ≤ (n:ℝ) →
    ∀ t, let m := (timeMeasure α).prod μ.law.toMeasure
    Integrable (sampledDerivative ν n v t) m ∧
      (∫ z, sampledDerivative ν n v t z ∂m) ≤
        K * (n:ℝ) ^ (-(1/2:ℝ)) * (1 + polygonMoment ν α γ t + baseReading ν α p t)

/-- Uniform upper bound on the averaged excess over the common tube. -/
def SeamBudget (ν : CriticalState) (μ : PolygonLabels) (α A K ρ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ v : ℝ, ∀ hv : v ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, n₀ ≤ n →
    ∀ hn : 256 ≤ n, ∀ hl : v ^ (-(8:ℝ)) ≤ (n:ℝ),
    let T := regularTrial μ hn hv.1 hl
    ∀ t, Integrable (T.seam ν (ρ/n) t) (T.law α) ∧
      (∫ z, T.seam ν (ρ/n) t z ∂T.law α) ≤
        K * (n:ℝ) ^ A * (1 + armReading ν α 1 t)

variable {ν : CriticalState} {μ : PolygonLabels} {n n₀ : ℕ}
    {α p γ A K ρ C η v : ℝ}

theorem sampledSide_continuous (n : ℕ) (v t : ℝ) :
    Continuous (fun z : ℝ × ℝ => sampledSide n v (t+z.1) z.2) := by
  have hr : Continuous (fun z : ℝ × ℝ => exp (t+z.1)) :=
    continuous_exp.comp (continuous_const.add continuous_fst)
  exact continuous_side n (continuous_radius n v continuous_snd hr) hr

theorem trial_edge_measurable (ν : CriticalState) (μ : PolygonLabels)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (η t : ℝ) :
    Measurable ((regularTrial μ hn hv hl).edge ν η t) :=
  measurable_edgeCost (planeEntropy ν) (by omega : 0 < n) (sampledSide_continuous n v t)
    (continuous_exp.comp (continuous_const.add continuous_fst)) η

theorem trial_seam_measurable (ν : CriticalState) (μ : PolygonLabels)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (η t : ℝ) :
    Measurable ((regularTrial μ hn hv hl).seam ν η t) :=
  measurable_seamCost (planeEntropy ν) (by omega : 0 < n) (sampledSide_continuous n v t)
    (continuous_exp.comp (continuous_const.add continuous_fst)) η

theorem trial_edge_le (ν : CriticalState) (μ : PolygonLabels)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hα : 0 < α) (hρ : ρ ∈ Icc 0 (π/2)) (t : ℝ) :
    let T := regularTrial μ hn hv hl
    ∀ᵐ z ∂T.law α, T.edge ν (ρ/n) t z ∈ Icc 0 (sampledDerivative ν n v t z) := by
  have : IsProbabilityMeasure (timeMeasure α) := timeMeasure.probability hα
  have hη : ρ/(n:ℝ) ∈ Icc 0 (turn n) :=
    ⟨div_nonneg hρ.1 (Nat.cast_nonneg _),div_le_div_of_nonneg_right
      (hρ.2.trans (half_le_self pi_pos.le)) (Nat.cast_nonneg _)⟩
  have hh : ∀ᵐ z ∂(regularTrial μ hn hv hl).law α, z.2 ∈ Icc (1/16:ℝ) (1/12) :=
    Measure.quasiMeasurePreserving_snd.ae μ.support
  filter_upwards [hh] with z hz
  have hr := exp_pos (t+z.1)
  have hq : exp (t+z.1) ≤ radius n v z.2 (exp (t+z.1)) :=
    (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 8)).trans (radius_lower hn hv hl hz hr)
  have hn' : 2 ≤ n := by omega
  exact ⟨edgeCost_nonneg (planeStripEntropy ν) (open_rounded _ _ _) _
    (hη.2.trans ((turn_half hn').2.trans (half_le_self pi_pos.le))),
    edgeCost_le_sideDerivative (planeStripEntropy ν) hn' hr hq hη⟩

theorem DerivativeBudget.regular (hd : DerivativeBudget ν μ α p γ K n₀)
    (hs : SeamBudget ν μ α A K ρ n₀) (hα : 0 < α) (hρ : ρ ∈ Icc 0 (π/2)) :
    RegularBounds ν μ α p γ A K ρ n₀ := by
  intro u hu m hm hn hl T t
  obtain ⟨hi,he⟩ := hd u hu m hm hn hl t
  obtain ⟨hj,hf⟩ := hs u hu m hm hn hl t
  have hh := trial_edge_le ν μ hn hu.1 hl hα hρ t
  have hk := hi.mono_nonneg
    (trial_edge_measurable ν μ hn hu.1 hl (ρ/m) t).aestronglyMeasurable
    (hh.mono fun _ hx => hx.1) (hh.mono fun _ hx => hx.2)
  exact ⟨hk,hj,(integral_mono_ae hk hi (hh.mono fun _ hx => hx.2)).trans he,hf⟩

theorem DerivativeBudget.bounds (hd : DerivativeBudget ν μ α p γ K n₀)
    (hs : SeamBudget ν μ α A K ρ n₀) (hr : PolygonRange α p γ A K ρ)
    (hρ : ρ ≤ π/2) (hc : Reserve p C η) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧ PolygonMean ν α p γ B ∧
      PolygonLoss ν α p C η δ L :=
  (hd.regular hs hr.time ⟨hr.fraction.le,hρ⟩).bounds hr hρ hc

end UniqueCFT.Selection.FiniteArm
end
