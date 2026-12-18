module

public import StressTensor.Affine.Family

/-! The finite adjacent-width comparison is linear in the Taylor
bound. Choose all physical thresholds before the window, keeping the
actual factor P in the column cost and in the crude estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Affine.Exchange

theorem comparison {ν : CriticalState} {A : Tensor} {b : ℕ} {K p η κ J : ℝ}
    (gain : Gain ν b K p) (hJ : 0 ≤ J)
    (hj : ∀ᶠ s : ℕ in atTop, ∀ (t : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s →
      64*(t:ℝ) ≤ R → R/t ≤ (s:ℝ)^η → Moving ν A R s t J κ) :
    Compare ν A (p-1) (min η (κ/4)) := by
  obtain ⟨c,hc,periods⟩ := exists_radius b
  obtain ⟨B,r₁,c₁,hB,hc₁,hl⟩ := localized ν A c hc
  obtain ⟨L,r₂,c₂,hL,hc₂,hcol⟩ := Local.Activate.exists_column ν A
  obtain ⟨E,hE,he⟩ := exists_exterior ν
  obtain ⟨P,hP,hp⟩ := crude ν A
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hp.and hj)
  obtain ⟨f,hf⟩ := eventually_atTop.mp he
  let δ := min η (κ/4)
  let Q := total K 1 E B c J L
  have hQ : 0 ≤ Q := total_nonneg gain.pos.le zero_le_one hE.le hB c hJ hL
  refine ⟨max Q (28*P),max (max r₁ r₂) (max f (n:ℝ)),min c (min c₁ c₂),
    le_max_of_le_left hQ, lt_min hc (lt_min hc₁ hc₂),?_⟩
  intro R s t M L' h ρ hi C hw T hT G hg
  have w := widths_of_admissible h
  have hR := w.pos
  have hG := size_nonneg ν G
  have hC := hw.nonneg
  have hs : n ≤ s := Nat.cast_le.mp (((le_max_right ..).trans (le_max_right ..)).trans h.large)
  have ht := hs.trans w.ordered
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast w.odd.pos
  let U := ((t:ℝ)/R)^(p-1) + (R/t)^4*(s:ℝ)^(-δ)
  have hu : 0 ≤ U := by unfold U; positivity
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
    have hκ' : 4*δ ≤ κ := by linarith only [show δ ≤ κ/4 from min_le_right η (κ/4)]
    have ha := small_volume w hk gain (hf R hR') hE.le hd hfar hm' hJ hw hi hT hg hL hcol'
    have hq : total K C E B c J L = Q * C := by unfold Q total; ring
    rw [hq,mul_right_comm Q C,mul_assoc _ C] at ha
    have hh : Q * transient R s t (p-1) κ ≤ max Q (28*P) * U :=
      (mul_le_mul_of_nonneg_left (reduced w hκ' hm (p-1)) hQ).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hu)
    exact ha.trans (mul_le_mul_of_nonneg_right hh (mul_nonneg hC hG))
  have hsmall : 64 * (s:ℝ) ≤ R := by linarith [w.small]
  have hs' := (hn s hs).1 w.odd R hsmall ρ C hw T hT G hg
  have ht' := (hn t ht).1 w.odd' R w.large ρ C hw T hT G hg
  rw [← mul_assoc _ C, mul_right_comm P _ C] at hs' ht'
  have ha := large_volume h (mul_nonneg hP.le hC) hs' ht' (not_le.mp hm).le (p-1)
  change _ ≤ 28*(P*C) * U * size ν G at ha
  rw [← mul_assoc 28, mul_right_comm (28*P) C U, mul_assoc _ C] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right ..) hu) (mul_nonneg hC hG))

theorem rates (ν : CriticalState) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ A : Tensor, Compare ν A η κ := by
  obtain ⟨b,K,p,gain⟩ := exists_gain ν
  obtain ⟨η,κ,hη,hκ,hj⟩ := Translation.uniform_displacement ν
  refine ⟨p-1,min η (κ/4),sub_pos.mpr gain.exponent,lt_min hη (by positivity),?_⟩
  intro A
  obtain ⟨J,hJ,hm⟩ := hj A
  exact comparison (η := η) (κ := κ) gain hJ hm

end StressTensor.Affine.Family
end
