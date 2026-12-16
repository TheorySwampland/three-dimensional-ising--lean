module

public import UniqueCFT.Model.Report.TrialQuadratic
public import UniqueCFT.Model.Report.AnalyticRaw
public import UniqueCFT.Analysis.Normal.Approach
import Mathlib.Tactic.Ring

/-! First derivative matching in the strong chart. Test the two
finite formulas on one real ray with exponentially small step. The
scalar derivatives then differ by a sequence tending to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open Filter Set Metric QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {r s C δ τ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x : RealSpace P.menu.A r} {Q : ℕ → Space P.menu.A r → Space P.menu.A s}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

structure Fit (D : Radial.Step P n w a) (hr : w.value < r) (hs : r < s)
    (x : RealSpace P.menu.A r) (Q : ℕ → Space P.menu.A r → Space P.menu.A s)
    (δ C τ : ℝ) : Prop where
  radius : 0 < δ
  nonneg : 0 ≤ τ
  lt : τ < 1
  analytic : ∀ j, AnalyticOnNhd ℂ (Q j) (ball (embed x) δ)
  bound : ∀ j, ∀ z ∈ ball (embed x) δ, ‖Q j z‖ ≤ C
  error : ∀ᶠ j in atTop, ∀ y ∈ ball x δ, ∀ b : Site → P.menu.A,
    |Radial.read w b (embedding a w hr (trial hs.le (Q j) y)) -
      D.trial (8*j) b (embedding a w hr y)| ≤ C*τ^j

namespace Fit

variable {hr : w.value < r} {hs : r < s} (h : Fit D hr hs x Q δ C τ)

include h in
theorem derivative_gap (v : RealSpace P.menu.A r) (b : Site → P.menu.A) :
    Tendsto (fun j => read r b (fderiv ℝ (trial hs.le (Q j)) x v) -
      fderiv ℝ (D.trial (8*j) b) (embedding a w hr x) (embedding a w hr v))
      atTop (𝓝 0) := by
  let J := embedding a w hr
  obtain ⟨B,hB⟩ := D.trial_direction (J x) (J v)
  apply NormalFamily.approach (C := C) (A := 4*C/δ^2*‖v‖^2) (B := B) h.nonneg h.lt
  intro ρ hρ hρ'
  have hp := h.nonneg.trans_lt hρ
  have ht : Tendsto (fun j : ℕ => x + ρ^j • v) atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ').smul_const v).const_add x
  filter_upwards [h.error,ht.eventually (ball_mem_nhds _ h.radius)] with j hj hy
  have h₁ := trial_direction hs.le h.radius (h.analytic j) (h.bound j) b v hy
  have h₂ := hB j b (ρ^j) ⟨pow_nonneg hp.le _,pow_le_one₀ hp.le hρ'.le⟩
  have h₃ := hj x (mem_ball_self h.radius) b
  have h₄ := hj _ hy b
  rw [radial_read] at h₃
  rw [radial_read,map_add,map_smul] at h₄
  rw [mul_assoc 2 C]
  exact NormalFamily.scalar_difference h₁ h₂ h₃ h₄

include h in
theorem derivative_limit (B : Radial.BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) (hx : embedding a w hr x ∈ B.domain)
    (v : RealSpace P.menu.A r) (b : Site → P.menu.A) :
    Tendsto (fun j => read r b (fderiv ℝ (trial hs.le (Q j)) x v)) atTop
      (𝓝 (Radial.read w b (D.derivativeLimit (embedding a w hr x) (embedding a w hr v)))) := by
  simpa only [sub_add_cancel,zero_add] using
    (h.derivative_gap v b).add (D.derivative_read B hn hw hx (embedding a w hr v) b)

include h in
theorem intertwine (B : Radial.BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) (hx : embedding a w hr x ∈ B.domain)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {v y : RealSpace P.menu.A r}
    (hy : Tendsto (fun j => fderiv ℝ (trial hs.le (Q j)) x v) U (𝓝 y)) :
    embedding a w hr y = D.derivativeLimit (embedding a w hr x) (embedding a w hr v) := by
  have he (b : Site → P.menu.A) : read r b y = Radial.read w b
      (D.derivativeLimit (embedding a w hr x) (embedding a w hr v)) :=
    tendsto_nhds_unique (((read r b).continuous.tendsto y).comp hy)
      ((h.derivative_limit B hn hw hx v b).mono_left hU)
  apply lp.ext
  funext k z
  rw [embedding_apply,D.derivative_layer B hn hw hx]
  simp only [he]

end Fit
end UniqueCFT.Report.Polymer.RealSpace
end
