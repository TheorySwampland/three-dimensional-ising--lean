module

public import StressTensor.Affine.Exchange.Split
public import StressTensor.Affine.Translation.Main
public import StressTensor.Local.Activate.Main

/-! Comparison at all sufficiently fine relative meshes. The two
positive powers are chosen once, independently of both cutoffs and of
the exterior test. There is no large-volume translation hypothesis. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem comparison_at {ν : CriticalState} {A : Tensor} {ρ : RealTest}
    {b : ℕ} {K p η κ J : ℝ} (gain : Gain ν b K p) (hJ : 0 ≤ J)
    (hj : ∀ᶠ s : ℕ in atTop, ∀ (t : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s →
      64*(t:ℝ) ≤ R → R/t ≤ (s:ℝ)^η → Moving ν A R s t J κ)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (rough : Rough ν ρ A) (locality : Localized ν A) :
    FullComparison ν ρ A (p-1) (min η (κ/4)) := by
  obtain ⟨c,hc,periods⟩ := exists_radius b
  obtain ⟨B,r₁,c₁,hB,hc₁,hl⟩ := locality c hc
  obtain ⟨L,r₂,c₂,hL,hc₂,hcol⟩ := Local.Activate.exists_column ν A
  obtain ⟨E,hE,he⟩ := exists_exterior ν
  obtain ⟨P,hP,hp⟩ := rough
  obtain ⟨C,hw⟩ := inner_smooth hi
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hp.and hj)
  obtain ⟨f,hf⟩ := eventually_atTop.mp he
  let δ := min η (κ/4)
  let Q := total K C E B c J L
  have hQ : 0 ≤ Q := total_nonneg gain.pos.le hw.nonneg hE.le hB c hJ hL
  refine ⟨max Q (28*P),
    max (max r₁ r₂) (max f (n:ℝ)),min c (min c₁ c₂),le_max_of_le_left hQ,
    lt_min hc (lt_min hc₁ hc₂),?_⟩
  intro R s t M L' h T hT G hg
  have w := widths_of_admissible h
  have hR := w.pos
  have hG := size_nonneg ν G
  have hs : n ≤ s := Nat.cast_le.mp (((le_max_right ..).trans (le_max_right ..)).trans h.large)
  have ht := hs.trans w.ordered
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast w.odd.pos
  have hu : 0 ≤ ((t:ℝ)/R)^(p-1) + (R/t)^4*(s:ℝ)^(-δ) := by positivity
  by_cases hm : R/t ≤ (s:ℝ)^δ
  · have hv : R/t ≤ (s:ℝ)^η :=
      hm.trans (Real.rpow_le_rpow_of_exponent_le h₀ (min_le_left ..))
    have hm' := (hn s hs).2 t R w.ordered w.comparable w.large hv
    obtain ⟨hd,hfar⟩ := hl R s t M L' (h.weaken ((le_max_left ..).trans (le_max_left ..))
      ((min_le_right ..).trans (min_le_left ..)))
    have hT' (i : Site) (e : i ∈ T) : R/2 < (latticeRadius i:ℝ) := by
      have hti := hT i e
      rw [Unit.norm_location hR] at hti
      linarith only [(lt_div_iff₀ hR).mp hti]
    have hcol' : ColumnAt ν A R s t G L :=
      hcol R s t M L' (h.weaken ((le_max_right ..).trans (le_max_left ..))
        ((min_le_right ..).trans (min_le_right ..))) T G hg hT'
    obtain ⟨k,hk⟩ := periods w (h.small.trans (min_le_left ..))
    have hR' : f ≤ R :=
      (((le_max_left ..).trans (le_max_right ..)).trans h.large).trans h.s_le
    have hκ' : 4*δ ≤ κ := by linarith only [show δ ≤ κ/4 from min_le_right ..]
    apply (small_volume w hk gain (hf R hR') hE.le hd hfar hm' hJ hw hi hT hg hL hcol').trans
    apply mul_le_mul_of_nonneg_right _ hG
    exact (mul_le_mul_of_nonneg_left (reduced w hκ' hm (p-1)) hQ).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hu)
  have hsmall : 64 * (s:ℝ) ≤ R := by linarith [w.small]
  have hs' := (hn s hs).1 w.odd R hsmall T hT G hg
  have ht' := (hn t ht).1 w.odd' R w.large T hT G hg
  exact (large_volume h hP.le hs' ht' (not_le.mp hm).le (p-1)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hu) hG)

theorem full_comparison {ν : CriticalState} {A : Tensor} {ρ : RealTest}
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (rough : Rough ν ρ A) (locality : Localized ν A) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ FullComparison ν ρ A η κ := by
  obtain ⟨b,K,p,gain⟩ := exists_gain ν
  obtain ⟨η,κ,J,hη,hκ,hJ,hj⟩ := Translation.exists_displacement ν A
  exact ⟨p-1,min η (κ/4),sub_pos.mpr gain.exponent,lt_min hη (by positivity),
    comparison_at (η := η) (κ := κ) gain hJ hj hi rough locality⟩

end StressTensor.Affine.Exchange
end
