module

public import StressTensor.IsingIII.RealTime.Transverse.Horizontal
public import StressTensor.IsingIII.RealTime.Transverse.Branch
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! Uniqueness in the transverse strip and on each overlap with a
complex time branch. The positive gaps assigned to the stress may be
chosen independently at every point of the overlap. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

section Uniqueness

open Complex Set

variable {F G : ℂ → ℂ} {d c l r : ℝ} {w : ℂ}

private theorem coincide {U : Set ℂ} (ho : IsOpen U) (hu : IsPreconnected U)
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) (hc : (c : ℂ) ∈ U)
    (he : ∀ᶠ s : ℝ in 𝓝[>] c, F s = G s) : EqOn F G U := by
  apply (hF.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hG.analyticOnNhd ho) hu hc
  apply mem_closure_of_tendsto ((continuous_ofReal.tendsto c).mono_left
    (nhdsWithin_le_nhds (s := Ioi c)))
  filter_upwards [self_mem_nhdsWithin,he] with s (hs : c < s) h
  exact ⟨h,fun e => hs.ne' (ofReal_injective e)⟩

theorem open_strip (d : ℝ) : IsOpen (strip d) := isOpen_lt continuous_im.abs continuous_const

theorem strip_unique (hd : 0 < d) (hF : DifferentiableOn ℂ F (strip d))
    (hG : DifferentiableOn ℂ G (strip d)) (he : ∀ s : ℝ, c < s → F s = G s) :
    EqOn F G (strip d) := by
  have hc : IsPreconnected (strip d) := by
    simp only [strip, abs_lt, ofPred_and]
    exact ((convex_halfSpace_gt imLm.isLinear (-d)).inter
      (convex_halfSpace_lt imLm.isLinear d)).isPreconnected
  exact coincide (open_strip d) hc hF hG
    (show (c : ℂ) ∈ strip d by simpa [strip] using hd)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact he s hs)

theorem window_unique (hF : DifferentiableOn ℂ F (strip d)) (hl : l < w.re) (hr : w.re < r)
    (hw : |w.im| < d) (hG : ∀ z : ℂ, l < z.re → z.re < r → DifferentiableAt ℂ G z)
    (he : ∀ s : ℝ, l < s → s < r → F s = G s) : F w = G w := by
  let U := {v : ℂ | (l < v.re ∧ v.re < r) ∧ |v.im| < d}
  have ho : IsOpen U :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (open_strip d)
  have hu : IsPreconnected U := by
    simp only [U, abs_lt, ofPred_and]
    exact (((convex_halfSpace_gt reLm.isLinear l).inter
      (convex_halfSpace_lt reLm.isLinear r)).inter
      ((convex_halfSpace_gt imLm.isLinear (-d)).inter
        (convex_halfSpace_lt imLm.isLinear d))).isPreconnected
  have hc : (w.re : ℂ) ∈ U :=
    ⟨⟨hl,hr⟩,by simpa using (abs_nonneg _).trans_lt hw⟩
  refine coincide ho hu (hF.mono (fun _ hz => hz.2))
    (fun z hz => (hG z hz.1.1 hz.1.2).differentiableWithinAt) hc ?_
    (show w ∈ U from ⟨⟨hl,hr⟩,hw⟩)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
    (nhdsWithin_le_nhds (s := Ioi w.re))] with s (hs : w.re < s) hs'
  exact he s (hl.trans hs) hs'

end Uniqueness

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H K d : ℝ} {F : ℂ → ℂ}

/-- A single holomorphic function, with all its restrictions to the
right and left ordered domains. The left domain uses the same complex
coordinate as the right one. -/
structure Glued (hH : 0 < H) (K d : ℝ) (F : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ F (strip d)
  positive : ∀ {δ : ℝ} (hδ : 0 < δ) {w : ℂ}, δ < w.re → |w.im| < d →
    F w = Transverse.positive D M y i j B ξ η hH K hδ w
  negative : ∀ {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {w : ℂ},
    δ < -w.re → -w.re < H → -w.re < K-ε → |w.im| < d →
      F w = Transverse.negative D M y i j B ξ η H K hδ hε w

theorem glue (hH : 0 < H) (hF : DifferentiableOn ℂ F (strip d))
    (hp : ∀ s : ℝ, ∀ hs : 0 < s, F s =
      ⟪ξ,D.gap M y i j hH hs (B ((timeHeat R).T K η))⟫_ℂ)
    (hn : ∀ s : ℝ, ∀ hs : 0 < s, 0 < H-s → ∀ hr : 0 < K-s,
      F ((-s : ℝ) : ℂ) = ⟪(timeHeat R).T (H-s) ξ,B (D.gap M y i j hs hr η)⟫_ℂ) :
    Glued D M y i j B ξ η hH K d F := by
  refine ⟨hF,?_,?_⟩
  · intro δ hδ w hw hd
    refine window_unique hF hw (lt_add_one _) hd
      (fun _ hl _ => positive_hol D M y i j B ξ η hH K hδ hl) ?_
    intro s hs _
    exact (hp s (hδ.trans hs)).trans (positive_real D M y i j B ξ η hH K hδ (hδ.trans hs) hs.le).symm
  · intro δ ε hδ hε w hw hl hr hd
    refine window_unique hF
      (show max (-H) (ε-K) < w.re by rw [max_lt_iff]; constructor <;> linarith)
      (show w.re < -δ by linarith) hd ?_ ?_
    · intro v hv hw'
      obtain ⟨hv₁,hv₂⟩ := max_lt_iff.mp hv
      exact negative_hol D M y i j B ξ η hδ hε (by linarith) (by linarith) (by linarith)
    · intro s hm hs
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
      have h₃ : 0 < -s := by linarith
      have h₄ : 0 < H - -s := by linarith
      have h₅ : 0 < K - -s := by linarith
      have he := (hn (-s) h₃ h₄ h₅).trans
        (negative_real D M y i j B ξ η hδ hε h₃ h₄ h₅ (by linarith) (by linarith)).symm
      rwa [neg_neg] at he

end StressTensor.IsingIII.RealTime.Transverse
end
