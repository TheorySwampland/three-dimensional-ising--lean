module

public import UniqueCFT.Model.Report.Gauge.Slope
public import UniqueCFT.Lattice.Report.Restart.Admit
public import UniqueCFT.Lattice.Report.Speed.Correction
public import UniqueCFT.Lattice.Report.Vector.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed block width, the physical bounds supply the hypotheses
of finite calibration. In particular, the gain is globally analytic
in the rooted log table and approaches its reference with small slope
on the actual allowed family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open Probe Restart Radial
open Instrument (likelihood)

variable {f : RealTest} {M : EvenMarker P f} {W V : Allowed P s} {A B : Allowed P (s*n)}
    {hn : 0 < n} {w : Weight} {a : P.menu.A} {u : P.menu.I} {α β : ℝ}

variable {d : ℕ} {L R q c η ξ : ℝ}

def admission (H : P.Ready n r) (L : ℝ) :=
  ∀ s, ∀ W : Allowed P s, ∀ i, P.applicable (s*n) i →
    ∀ θ ∈ Set.Icc (1-r) (1+r), ∃ Y : Allowed P (s*n),
      W.Follows Y H.width (θ*W.referenceGain n) ∧ Y.slot = i ∧
      ∀ θ' ∈ Set.Icc (1-r) (1+r), ∀ Z : Allowed P (s*n),
        W.Follows Z H.width (θ'*W.referenceGain n) → Z.slot = i →
          LetterClose Y Z (L*|θ-θ'|)

def contracts (P : Protocol ν p) (n : ℕ) (η : ℝ) : Prop :=
  ∀ {s : ℕ} {W V : Allowed P s} {A B : Allowed P (s*n)}
    {hn : 0 < n} {D α : ℝ}, W.Follows A hn (α * W.referenceGain n) →
    V.Follows B hn (α * V.referenceGain n) → A.slot = B.slot → |α| ≤ 2 →
    Close W V D → 0 < D → LetterClose A B (η*D)

def resolves (M : EvenMarker P f) (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ {s : ℕ} {W : Allowed P s} {hn : 0 < n} {A : Allowed P (s*n)} {α : ℝ},
    W.Follows A hn (α * W.referenceGain n) → SpinLocal (inner (s*n) 0 ρ) (central M A)

def signal (P : Protocol ν p) (n : ℕ) (good : ℕ → Prop) (f : RealTest) (q c ε : ℝ) :=
  ∀ s, good s → ∀ W : Allowed P s, |response W n f 1 - q| ≤ ε ∧
    ∀ α β : ℝ, α ∈ Set.Icc (1/2) 2 → β ∈ Set.Icc (1/2) 2 → α ≤ β →
      2*c*(β-α) ≤ response W n f β - response W n f α

def calibrated (D : Step P n w a) (u : P.menu.I) (good : ℕ → Prop) (r δ : ℝ) : Prop :=
  D.slot = u ∧
    (∀ s, ∀ W : Allowed P s, P.applicable (s*n) u → good s →
      |D.parameter s W / W.referenceGain n - 1| ≤ r) ∧
    ∀ s, ∀ W V : Allowed P s, P.applicable (s*n) u → good s → ∀ t > (0:ℝ),
      Close W V t → LetterClose W V t →
        |D.parameter s W / W.referenceGain n - D.parameter s V / V.referenceGain n| ≤ δ*t

set_option maxHeartbeats 900000 in
theorem physical (M : EvenMarker P f) (u : P.menu.I) (good : ℕ → Prop)
    (H : P.Ready n r) (had : admission H L) (hr : r ≤ 1/2) (hL : 0 ≤ L)
    (hR : P.R ≤ R) (hc : 0 < c) (hC : 0 ≤ C) (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hf : ∀ D, 0 < D → Forecast ν D R C)
    (he : 0 ≤ ε) (he' : ε + ε ≤ c*r) (hd : drift C m L ε ≤ c)
    (hs : ∀ s, 0 < s → Small ν (s*n) ρ ε) (ht : resolves M n ρ)
    (hsig : signal P n good f q c ε)
    (hη : 0 ≤ η) (hξ : 0 < ξ) (hb : outputCost P C m * η ≤ ξ/2)
    (hcon : contracts P n η) (hδ : (1+4/c) * ξ ≤ δ)
    (J : P.Certified d n) (hinit : ∀ s, ∀ W : Allowed P s, ∀ b,
      |W.automatic d n b / W.referenceGain n - 1| ≤ r)
    (w : Weight) (a : P.menu.A) :
    ∃ D : Step P n w a, calibrated D u good r δ := by
  obtain ⟨j,hj⟩ := fine_choice H.width C m (half_pos hξ)
  let F := fun s => { _W : Allowed P s | P.applicable (s*n) u ∧ good s }
  let Q := trial M w u a H.width j
  have h₀ : ∀ s, ∀ W ∈ F s, |Q (W.radial w a) (W.referenceGain n) - q| ≤ c*r := by
    intro s W hW
    obtain ⟨Y,hy,hi,_⟩ := had s W u hW.1 1
      ⟨sub_le_self _ H.tolerance.le,le_add_of_nonneg_right H.tolerance.le⟩
    have h₁ := sample_center M w a j (hs s W.pos) he hy hi (ht hy)
    rw [sample,one_mul] at h₁
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ (hsig s hW.2 W).1).trans he')
  have h₁ : ∀ s, ∀ W ∈ F s, ∀ α ∈ Set.Icc (1-r) (1+r), ∀ β ∈ Set.Icc (1-r) (1+r), α ≤ β →
      c*(β-α) ≤ sample M w u a H.width j W β - sample M w u a H.width j W α ∧
      sample M w u a H.width j W β - sample M w u a H.width j W α ≤ (4+c)*(β-α) := by
    intro s W hW α ha β hb' hab
    obtain ⟨A,hy,hi,hl⟩ := had s W u hW.1 α ha
    obtain ⟨B,hz,hi',_⟩ := had s W u hW.1 β hb'
    have hα := small_interval hr (interval_gap ha)
    have hβ := small_interval hr (interval_gap hb')
    exact sample_slope M w a j (hf _ A.pos) hR hC hm hm' (hs s W.pos) he hL hy hi hz hi'
      hα hβ hab (ht hy) (ht hz) (hl β hb' B hz hi') hd ((hsig s hW.2 W).2 α β hα hβ hab)
  have h₂ : ∀ s, ∀ W ∈ F s, ∀ V ∈ F s, ∀ t > (0:ℝ), Close W V t → LetterClose W V t →
      (∀ i x b, |(W.conditional i x).mass b - (V.conditional i x).mass b| ≤ conditionCost C m*t) ∧
      ∀ α ∈ Set.Icc (1-r) (1+r),
        |sample M w u a H.width j W α - sample M w u a H.width j V α| ≤ ξ*t := by
    intro s W hW V hV t hpos hcl hlt
    refine ⟨condition_estimate (hf _ W.pos) hR hC hm hm' hpos.le hlt,?_⟩
    intro α ha
    obtain ⟨A,hy,hi,_⟩ := had s W u hW.1 α ha
    obtain ⟨B,hz,hi',_⟩ := had s V u hV.1 α ha
    have hα := small_interval hr (interval_gap ha)
    have hα' : |α| ≤ 2 := by
      rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hα.1)]
      exact hα.2
    have hu := hcon hy hz (hi.trans hi'.symm) hα' hcl hpos
    exact (sample_change M w a j (hf _ W.pos) (hf _ A.pos) hR hC hm hm' hpos.le hη hlt hu
      hy hi hz hi').trans (mul_le_mul_of_nonneg_right
        ((add_le_add hb hj).trans_eq (add_halves _)) hpos.le)
  obtain ⟨G,hG,hg,hg'⟩ := J.calibration w a a F Q hc
    (show c ≤ 4+c by linarith) ⟨H.tolerance,hr⟩ hξ (trial_analytic M w u a H.width j)
    (fun s W _ => hinit s W a) h₀ h₁ h₂
  refine ⟨⟨H.width,u,G,hG⟩,rfl,fun s W hi hh => hg s W ⟨hi,hh⟩,?_⟩
  intro s W V hi hh t hp hcl hlt
  exact (hg' s W ⟨hi,hh⟩ V ⟨hi,hh⟩ t hp hcl hlt).trans
    (mul_le_mul_of_nonneg_right hδ hp.le)

end UniqueCFT.Report.Gauge
end
