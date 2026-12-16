module

public import UniqueCFT.Model.Report.Local
public import UniqueCFT.Model.Report.History
public import UniqueCFT.Lattice.Report.Restart.Orbit
public import UniqueCFT.Lattice.Report.Restart.Contraction
import Mathlib.Tactic.Linarith

/-! Restart the calibrated dynamics at a late time. On every fixed
forward interval close to the same stable observation, both histories
use the same local policy and all letter errors decay geometrically. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D Filter Set Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : P.menu.I}

namespace Restart

theorem strong_two (W U : Allowed P s) : Strong W U 2 := by
  refine ⟨close_two W U,?_⟩
  intro b
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const (μ := ν.val.toMeasure) ((2:ℝ)^2)) (.of_forall ?_)).trans_eq ?_
  · intro σ
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h (q : Law P.menu.A) : |q.mass b| ≤ 1 := (abs_of_pos (q.positive b)).trans_le (q.le_one b)
    exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (by norm_num))
  simp

end Restart

namespace Radial

open Restart

variable {w : Weight} {a : P.menu.A} {g : Gain P} {V G : Set LawProfile}
    {x : LawProfile} {δ : ℝ} {j : ℕ → ℕ}

namespace Chart

variable {C : Chart P n w a i g V}

theorem History.decay (R : C.History)
    (hcon : Contractive P n i C.activeGain (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V))
    (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (magneticOrbit ν p ∘ C.grid.time ∘ j) atTop (𝓝 x))
    (k : ℕ) :
    ∀ᶠ l in atTop, Strong ((C.orbit.suffix (j l)).state k) ((R.path (j l)).state k) (error k) := by
  induction k with
  | zero =>
    simpa only [error,pow_zero,mul_one] using
      (show ∀ᶠ l in atTop, Strong ((C.orbit.suffix (j l)).state 0) ((R.path (j l)).state 0) 2 from
        .of_forall fun _ => strong_two _ _)
  | succ k ih =>
    filter_upwards [ih,R.fixed_slot hs hx hv hj hy k,
      (ChartGrid.stable_ahead C.shift hs hx hj hy (k+1)).eventually hv] with l h hl hm
    let s := scale (scale C.s n (j l)) n k
    have hi : P.applicable (s*n) i :=
      Eq.mp (congrArg (P.applicable (s*n)) hl.2) ((R.path (j l)).state (k+1)).applies
    have hg : magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V := by
      change magneticOrbit ν p (Real.log (scale (scale C.s n (j l)) n (k+1) : ℝ)) ∈ V
      rw [← Orbit.suffix_width]
      exact hm
    have h₁ := (C.orbit.suffix (j l)).follows k
    have h₂ := (R.path (j l)).follows k
    rw [C.orbit.suffix_policy (j l) g C.follows k,C.agree s _ hi hg] at h₁
    rw [R.policy,C.agree s _ hi hg] at h₂
    rw [error_succ]
    exact hcon.strong hi hg h₁ h₂ hl.1 hl.2 h (error_pos k)

theorem restarts_of_contraction (C : Chart P n w a i g V)
    (H : P.Ready n δ) (hG : ∀ s, ∀ W : Allowed P s, |g s W / W.referenceGain n - 1| ≤ δ)
    (hcon : Contractive P n i C.activeGain (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V))
    (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) : C.Restarts x := by
  obtain ⟨R⟩ := C.history H hG
  intro ε he
  obtain ⟨d,hd,hr⟩ := uniform_radial P w (half_pos he)
  obtain ⟨η,hη,hq⟩ := uniform_q P hd
  obtain ⟨k,hk⟩ := (error_limit.eventually_le_const hη).exists
  obtain ⟨q,_,hu⟩ := R.finite_limit hs hx hv hc k
  refine ⟨k,q,?_⟩
  intro j hj hy
  filter_upwards [R.decay hcon hs hx hv hj hy k,
    Metric.tendsto_nhds.mp (hu j hj hy) _ (half_pos he)] with l hl hu'
  have hb : LetterClose ((C.orbit.suffix (j l)).state k) ((R.path (j l)).state k) η :=
    fun z b => (hl.letter (error_pos k) z b).trans hk
  have h := hr (hq hb a)
  rw [Orbit.suffix_radial] at h
  exact (dist_triangle _ (R.value k (j l)) _).trans
    ((add_le_add h hu'.le).trans_eq (add_halves ε))

end Chart

theorem Step.fixed_chart (D : Step P n w a) (H : P.Ready n δ) (hn : 1 < n)
    (hG : ∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
      magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
      |D.parameter s W / W.referenceGain n - 1| ≤ δ)
    (hV : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m D.slot)
    (hcon : Contractive P n D.slot D.parameter (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V))
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (ho : IsOpen V) :
    ∃ C : Chart P n w a D.slot (D.policy V) V, C.activeGain = D.parameter ∧
      ∀ y ∈ G ∩ V, ∃ q ∈ C.block.domain, C.fiber y = {q} ∧ C.block.step q = q := by
  obtain ⟨C,he⟩ := D.chart H hn hG hV
  refine ⟨C,he,?_⟩
  intro y hy
  have hv := ho.mem_nhds hy.2
  exact C.fixed_state hs hy.1 hv (hc hy.1)
    (C.restarts_of_contraction H (D.policy_close H hG) (by rw [he]; exact hcon)
      hs hy.1 hv (hc hy.1))

end Radial
end UniqueCFT.Report
end
