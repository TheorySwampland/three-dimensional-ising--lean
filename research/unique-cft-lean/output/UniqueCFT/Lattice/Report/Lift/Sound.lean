module

public import UniqueCFT.Lattice.Report.Lift.Distance
public import UniqueCFT.Lattice.Report.Lift.Family
public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Lift.Perturb
public import UniqueCFT.Lattice.Report.Vector.Value

/-! Restrict an actual analytic step to a magnetic tangent at which
one slot and calibration apply. Physical estimates need only hold
at late microscopic widths approaching this tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a} {μ : FieldLaw} {Δ : ℝ}
    {s : ℕ → ℕ} {good : ℕ → Prop} {K H : Kernel P.menu.A}

structure Sound (D : Step P n w a) (μ : FieldLaw) (Δ : ℝ) (good : ℕ → Prop) : Prop where
  sample : ∃ s, Width ν p μ s
  scale : IsScaleCovariant μ Δ
  interior : Interior P D.slot n
  fits : (P.menu.rule D.slot).Fits n
  stable : ∀ {s}, Width ν p μ s → ∀ᶠ j in atTop, P.applicable (s j) D.slot ∧ good (s j)
  margin : ∀ s, P.applicable (s*n) D.slot → good (s*n) →
    ∀ W : Allowed P s, W.error n D.slot (D.parameter s W) ≤ P.menu.slack/2
  contraction : Restart.Contractive P n D.slot D.parameter good

def setting (D : Step P n w a) (μ : FieldLaw) (K : Kernel P.menu.A) :=
  D.gain (encoded P μ K w a)

def step (D : Step P n w a) (μ : FieldLaw) (Δ : ℝ) (K : Kernel P.menu.A) :=
  after P D.slot K n D.positive Δ (setting D μ K)

theorem Mixed.setting_limit {W : ∀ j, Allowed P (s j)}
    (h : Mixed s W μ K) (D : Step P n w a) :
    Tendsto (fun j => D.parameter (s j) (W j)) atTop (𝓝 (setting D μ K)) :=
  (D.analytic _).continuousAt.tendsto.comp (h.tendsto_radial w a)

theorem Width.comp_joint {t : ℕ → ℕ} (h : Width ν p μ s)
    (ht : Tendsto t atTop atTop) {W V : ∀ j, Allowed P (s j)} (hh : Joint s W V μ K H) :
    Width ν p μ (s ∘ t) ∧ Joint (s ∘ t) (fun j => W (t j)) (fun j => V (t j)) μ K H :=
  ⟨h.comp ht,fun S T x y F => (hh.left S T x y F).comp ht,
    fun S T x y F => (hh.right S T x y F).comp ht,fun S T x y F => (hh.both S T x y F).comp ht⟩

namespace Sound

variable (h : Sound D μ Δ good)

include h

theorem inputs (hK : Eligible P D.slot μ K) (hH : Eligible P D.slot μ H) :
    ∃ (s : ℕ → ℕ) (W V : ∀ j, Allowed P (s j)), Width ν p μ s ∧ Joint s W V μ K H ∧
      ∀ j, P.applicable (s j*n) D.slot ∧ good (s j*n) := by
  obtain ⟨s,hs⟩ := h.sample
  obtain ⟨t,ht,W,V,hW,hV,hB⟩ := hs.paired ((h.stable hs).mono fun _ hv => hv.1) hK hH
  have ht' := hs.comp ht.tendsto_atTop
  have hh : Joint (s ∘ t) W V μ K H := ⟨hW,hV,hB⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.stable (ht'.next h.scale D.positive))
  obtain ⟨hw,hu⟩ := ht'.comp_joint (tendsto_add_atTop_nat m) hh
  exact ⟨_,_,_,hw,hu,fun j => hm _ (Nat.le_add_left m j)⟩

theorem advance {s : ℕ} (hi : P.applicable (s*n) D.slot) (hg : good (s*n))
    (W : Allowed P s) : ∃ Y : Allowed P (s*n), D.Realized W Y := by
  have he := (h.margin s hi hg W).trans (half_le_self P.menu.room.le)
  exact ⟨W.advance hi h.fits he,W.advance_follows D.positive hi h.fits he,rfl⟩

theorem realized (hk : Eligible P D.slot μ K) : Realized P μ K := by
  obtain ⟨s,hs⟩ := h.sample
  exact hk.realized hs ((h.stable hs).mono fun _ v => v.1)

theorem supported :
    ∃ r, 0 < r ∧ r < P.menu.radius D.slot ∧
      ∀ {K : Kernel P.menu.A}, Eligible P D.slot μ K → Local (step D μ Δ K) r := by
  obtain ⟨r,hr,hr',hu⟩ := h.interior.support D.positive
  exact ⟨r,hr,hr',fun hk => hu hk.support Δ _⟩

end Sound
end UniqueCFT.Report.Lift
end
