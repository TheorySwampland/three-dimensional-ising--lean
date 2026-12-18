module

public import StressTensor.Affine.FamilyRate

/-! Geometric telescoping with a common threshold for every compact
window. The derivative bound P and the exterior first absolute moment
are single factors in the estimate at every step. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Affine.Exchange (WindowBound)

variable {ν : CriticalState} {A : Tensor} {η κ : ℝ}

def Bounded (ν : CriticalState) (A : Tensor) (κ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R : ℝ, 1 ≤ R → (s:ℝ)/R ≤ c → ∀ ρ : RealTest, Small ρ → ∀ P, WindowBound ρ P →
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
      |full ν ρ A R s G| ≤ C * (1 + (R/s)^4*(s:ℝ)^(-κ)) * (P * size ν G)

theorem Compare.short (h : Compare ν A η κ) :
    ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧ c ≤ 1/64 ∧
      (∀ R u : ℝ, 0 < R → 0 < u → u/R ≤ c → u*(R/u)^(1/2:ℝ) ≤ R/16) ∧
      ∀ ρ : RealTest, Small ρ → ∀ P, WindowBound ρ P →
      ∀ R T, Outside R T → ∀ G, SpinLocal T G →
        Short (frozen ν ρ A G R) (1/2) η κ (B * (P*size ν G)) r c := by
  obtain ⟨K,r,c,hK,hc,hcomp⟩ := h
  obtain ⟨a,ha,hac,_,hf⟩ := small_cutoff (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (lt_min hc (by norm_num : (0:ℝ)<1/64))
  refine ⟨K,r,a,hK,ha,(le_min_iff.mp hac).2,fun R u hr hu he => (hf R u hr hu he).2,?_⟩
  intro ρ hi P hw R T ht G hg S s t M hS hs ho hr hst hq hu hM hm
  have hp := zero_lt_one.trans_le hS
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  have htp := hsp.trans_le hst
  have hG := mul_nonneg hw.nonneg (size_nonneg ν G)
  unfold frozen
  by_cases he : S = R
  · subst S
    have hs' := hf R s hp hsp ((div_le_div_of_nonneg_right hst hp.le).trans hu)
    have ht' := hf R t hp htp hu
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_right_comm K]
    refine (hcomp R s t _ M ⟨hS,hs,ho,hr,hst,hq,hu.trans (le_min_iff.mp hac).1,
      hs'.1, ht'.1.trans hM, hs'.2, hm⟩ ρ hi P hw T ht G hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ hG
    apply mul_le_mul_of_nonneg_left _ hK
    unfold geometric rigid
    exact add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hp.le hsp hst) _) (by positivity))
  rw [ite_eq_right he,ite_eq_right he,sub_self,abs_zero]
  unfold geometric rigid
  positivity

theorem Compare.bounded (h : Compare ν A η κ)
    (hη : 0 < η) (hκ : 0 < κ) : Bounded ν A κ := by
  obtain ⟨B,r,c,hB,hc,hc',hf,hshort⟩ := h.short
  obtain ⟨J,hJ,hj⟩ := crude ν A
  obtain ⟨m,hm⟩ := eventually_atTop.mp hj
  have hfac := factor_pos hη
  refine ⟨J*(3/c)^3 + B*(3 + factor η), c, by positivity, hc, ?_⟩
  filter_upwards [eventually_ge_atTop m,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hsm hr hs R hR hsr ρ hi P hw T hT G hG
  have hp := zero_lt_one.trans_le hR
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  obtain ⟨t,ht,hst,ht',ht''⟩ := last_width hs hp hc hsr
  have htp : 0 < (t:ℝ) := by exact_mod_cast ht.pos
  have htt : 64 * (t:ℝ) ≤ R := by linarith only [(div_le_iff₀ hp).mp (ht'.trans hc')]
  have hg := mul_nonneg hw.nonneg (size_nonneg ν G)
  have hvv := hm _ (hsm.trans hst) ht R htt ρ P hw T hT G hG
  have hfit := hf R t hp htp ht'
  have hh := (hshort ρ hi P hw R T hT G hG).compare hf (mul_nonneg hB hg) hη hκ
    hR hs ht hr (by exact_mod_cast hst) ht' le_rfl hfit
  simp [frozen] at hh
  rw [mul_right_comm B] at hh
  have hv := Real.rpow_le_one (div_nonneg htp.le hp.le)
    (ht'.trans (hc'.trans (by norm_num))) hη.le
  have he := (abs_sub_abs_le_abs_sub (full ν ρ A R s G)
    (full ν ρ A R t G)).trans (abs_sub_comm _ _).le
  have hz := add_le_add hh hvv
  rw [← add_mul] at hz
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ B*(3 + factor η) by positivity)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hp.le htp.le) ht'' 3) hJ.le
  have hj' : 0 ≤ (J*(3/c)^3 + B*(1+factor η))*((R/s)^4*(s:ℝ)^(-κ)) := by positivity
  have hu' := hz.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ (J*(3/c)^3 + B*(3 + factor η))*(1 + (R/s)^4*(s:ℝ)^(-κ))
      by linarith only [ha,hb,hj']) hg)
  linarith only [hu',he]

end StressTensor.Affine.Family
end
