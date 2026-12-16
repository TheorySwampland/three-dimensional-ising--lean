module

public import UniqueCFT.Model.Report.Null.OuterResponse
public import UniqueCFT.Model.Report.Null.VacuumEstimate
public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorSequence

/-! A common finite spectral cutoff and a common outer window
for the entire exterior part of a marked lattice correlation.
Both choices precede the moving scales and lattice positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open Rigidity.Profile (Cutoff site exterior Grid separation)
open Arc (Mark Position)
open Arc.Far
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    {χ ζ : Position → ℝ} {r s : ℝ} {d : ℕ}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem LevelFamily.far_series
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hq : Resampling.realPart B q = encoded P μ K w a) (hc : Resampling.RegularEnergy w a q)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (hV : Fourth ℓ V) (hz : ∀ e < 3, (F.marker e).L V = 0)
    (l : A →ₗ[ℝ] ℝ) (Z : Module.End ℝ (Mark A ↥(level hcf.1 3)))
    (v : τ → Mark A ↥(level hcf.1 3)) (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hd : 0 < d) :
    let J := outer_reading hμ hcf h hs hk hf hL hr hn F.system F.marker Z v
    ∃ U D' : ℕ, 0 < U ∧
      ∀ {k : ℕ → ℕ} {y : ℕ → Grid (τ × Fin 3)} {ε : ℕ → ℝ}, Tendsto k atTop atTop →
      (∀ᶠ j in atTop,
        let x := site n (k j) (y j)
        let H := (n:ℝ)^(k j)
        0 < ε j ∧ H ≤ (H*ε j)^d ∧ ‖x‖ + r*ε j ≤ H ∧ (r+1)*ε j ≤ (separation τ).val x) →
      Tendsto (fun j =>
        let x := site n (k j) (y j)
        let H := (n:ℝ)^(k j)
        (∑' z, exterior χ x (ε j) (site n (k j) z) * far_sample J ℓ l V (k j) (y j) z) -
        ∑ e ∈ insert (3:ℝ) (retainedLevels hμ hcf 3 D'),
          Entry.lattice n χ ζ (far_sample J ℓ l)
            ((F.marker e).M ((F.marker e).L V)) (k j) (y j) (ε j) (H^U)) atTop (𝓝 0) := by
  intro J
  obtain ⟨Q,C,hC,ht⟩ := outer_response hμ hcf h hs hk hf hL hr hn F.system F.marker
    hℓ.meanContinuous hV l Z v hχ hζ
  obtain ⟨D',hu⟩ := far_marked_sum hμ hcf h hs hk hf hL hr hn F.system F.marker F.reverse
    F.invisible hq hc F.continuous hℓ.meanContinuous hℓ.kill Z v l 3 hχ hζ hd (Q+1+1) 1
  obtain ⟨K',_,he⟩ := hu V hz
  refine ⟨Q+1,D',Nat.succ_pos _,?_⟩
  intro k y ε hm hp
  have hH := (tendsto_pow_atTop_atTop_of_one_lt (Rigidity.Profile.base_one hn)).comp hm
  have hw : Tendsto (fun j => C/(n:ℝ)^(k j) + K'/(n:ℝ)^(k j)) atTop (𝓝 0) := by
    simpa only [zero_add] using!
      (tendsto_const_nhds (x := C)).div_atTop hH |>.add ((tendsto_const_nhds (x := K')).div_atTop hH)
  apply squeeze_zero_norm' _ hw
  filter_upwards [Rigidity.Profile.exterior_window hχ hn (Nat.succ_pos Q) hm s hp]
    with j hj
  obtain ⟨_,h₁,hx,h₂,hε,hs',h₃,h₄,h₅,h₆⟩ := hj
  have h₇ := (ht (k j) (y j) (ε j) _ hx hε h₂ h₅).trans
    (response_rate (A := Q+1) (p := 1) h₁ hC (Nat.le_succ _))
  have h₈ := he (k j) (y j) (ε j) _ hε hs' h₃ h₄ h₅ h₆
  rw [pow_one,abs_sub_comm] at h₇
  rw [pow_one] at h₈
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans (add_le_add h₇ h₈)

end UniqueCFT.Report.Null
end
