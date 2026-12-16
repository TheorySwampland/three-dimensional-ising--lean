module

public import UniqueCFT.Model.Report.Gauge.Late
public import UniqueCFT.Model.Report.Slot
public import UniqueCFT.Lattice.Report.Restart.Selector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical, locally selected analytic calibration for every stable
magnetic tangent. The occupation neighborhood and the alphabet are
fixed before choosing the coarsening ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory QFTInfra.Foundation
open Filter Selection Restart Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {G : Set LawProfile}
    {x : LawProfile} {r₀ : ℝ}

set_option maxHeartbeats 800000 in
theorem stable_calibration (hs : StableOn (magneticOrbit ν p) G)
    (hg : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G)
    (hr₀ : r₀ < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r₀) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < L ∧
    ∃ P : Protocol ν p, Nonempty (Marker P) ∧ Tame P ∧
    ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      (∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m i) ∧
      ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, Admissible P n r L ∧ admission H L ∧
        ∀ (w : Weight) (a : P.menu.A), ∃ D : Step P n w a,
          calibrated D i (fun s => magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V) r δ := by
  have hpc : HasCompactSupport ⇑p.test :=
    (isCompact_closedBall (0 : Point 2) r₀).of_isClosed_subset (isClosed_tsupport _) hp
  obtain ⟨c,hc,hprobe⟩ := Probe.stable hs hg hx hpc
  obtain ⟨m,d,t,B,R,hm,hd,ht,_,hB,hR,hR',N,g,hg',hP⟩ := exists_tame_selector ν p
  obtain ⟨r,L,hr,hr',hL,had⟩ := uniform_admit_square ν p hB hd hm g hg'
  obtain ⟨C,hC,hf⟩ := uniform_forecast ν hR hR'
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε + ε ≤ (c/2)*r ∧ drift C (m/2) L ε ≤ c/2 := by
    have he' : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ (c/2)*r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin,he',drift_tiny C (m/2) L (half_pos hc)]
      with ε hε h₁ h₂
    exact ⟨hε,by linarith only [h₁],h₂⟩
  obtain ⟨ε,hε,hε',hsmall⟩ := he.exists
  obtain ⟨ρ,hρ,_,hsρ⟩ := late_small ν hε
  obtain ⟨f,q,hfc,hft,hread⟩ := hprobe ε (min t ρ) hε (lt_min ht hρ)
  obtain ⟨P,hm',hd',hmark,⟨M⟩,hslope,hR'',htame⟩ :=
    hP f hfc (hft.trans (Metric.ball_subset_ball (min_le_left _ _)))
  obtain ⟨i,U,hU,hxU,hi⟩ := P.local_slot (hg hx)
  obtain ⟨V,hV,hxV,hv⟩ := hread P
  refine ⟨r,L,hr,hr',hL,P,hmark,htame,i,U ∩ V,hU.inter hV,⟨hxU,hxV⟩,
    hi.mono (fun _ h h' => h h'.1),?_⟩
  intro δ hδ
  let good := fun n s : ℕ => magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ U ∩ V
  have hsig : ∀ᶠ n : ℕ in atTop, signal P n (good n) f q (c/2) ε := by
    filter_upwards [hv] with n h s h' W
    rw [show (2:ℝ)*(c/2) = c by ring]
    exact h s h'.2 W
  exact late M i good hr hr' hL.le hR'' (half_pos hc) hC.le (half_pos hm)
    (div_le_div_of_nonneg_right hm' (by norm_num)) hf hε.le hε' hsmall hsρ hρ hfc
    (hft.trans (Metric.ball_subset_ball (min_le_right _ _))) hsig (had P hm' hd' hslope)
    htame hr₀ hp hδ

theorem stable_step (hs : StableOn (magneticOrbit ν p) G)
    (hg : G ⊆ clusterSet (magneticOrbit ν p)) (hx : x ∈ G)
    (hr₀ : r₀ < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r₀) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < L ∧
    ∃ P : Protocol ν p, Nonempty (Marker P) ∧ Tame P ∧
    ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      (∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m i) ∧
      ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, Admissible P n r L ∧
        (∀ s, ∀ W : Allowed P s, ∀ i, P.applicable (s*n) i →
          ∀ θ ∈ Set.Icc (1-r) (1+r), ∃ Y : Allowed P (s*n),
            W.Follows Y H.width (θ*W.referenceGain n) ∧ Y.slot = i ∧
            ∀ θ' ∈ Set.Icc (1-r) (1+r), ∀ Z : Allowed P (s*n),
              W.Follows Z H.width (θ'*W.referenceGain n) → Z.slot = i →
                LetterClose Y Z (L*|θ-θ'|)) ∧
        ∀ (w : Weight) (a : P.menu.A), ∃ D : Step P n w a, D.slot = i ∧
          (∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
            magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
              |D.parameter s W / W.referenceGain n - 1| ≤ r) ∧
          ∀ s, ∀ W W' : Allowed P s, P.applicable (s*n) i →
            magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V → ∀ δ > (0:ℝ),
            Close W W' δ → LetterClose W W' δ →
            |D.parameter s W / W.referenceGain n - D.parameter s W' / W'.referenceGain n| ≤
              min (1/16) (1/(4*L)) * δ := by
  obtain ⟨r,L,hr,hr',hL,P,hM,hT,i,V,ho,hx',hi,h⟩ := stable_calibration hs hg hx hr₀ hp
  exact ⟨r,L,hr,hr',hL,P,hM,hT,i,V,ho,hx',hi,h (min (1/16) (1/(4*L))) (by positivity)⟩

end UniqueCFT.Report.Gauge
end
