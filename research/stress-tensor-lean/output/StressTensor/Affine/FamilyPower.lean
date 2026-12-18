module

public import StressTensor.Affine.FamilyChain

/-! Both power-width estimates with constants independent of the scalar
test, including its Taylor bound P and the exterior cylinder. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Affine.Exchange (WindowBound)
open StressTensor.Unit (Regime width_pos)

variable {ν : CriticalState} {A : Tensor} {η κ l ω δ τ R C B r c M L K : ℝ}
    {N s t : ℕ}

def Weighted (ν : CriticalState) (A : Tensor) (l ω τ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2*R →
    ∀ ρ : RealTest, Small ρ → ∀ P, WindowBound ρ P → ∀ T, Outside R T →
      ∀ G, SpinLocal T G →
        |variableCut ν ρ A l ω R R G| ≤ C * (P*size ν G) ∧
        |variableCut ν ρ A l ω R S G - variableCut ν ρ A l ω R R G| ≤
          C * R^(-τ) * (P*size ν G)

theorem change_cost (h : Admissible r c R s t M L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : loss η κ N R s t M L ≤ K) :
    C * (R/t)^3 * L^(-(N:ℝ)) + (B * (((t:ℝ)/R)^η + (R/t)^4*(s:ℝ)^(-κ)) +
      C * (R/s)^3 * M^(-(N:ℝ))) ≤ (B+27*C)*K := by
  have hp := zero_lt_one.trans_le h.radius
  have hm := (by norm_num : (0:ℝ) ≤ 4).trans h.cutoff
  have hl := (by norm_num : (0:ℝ) ≤ 4).trans h.cutoff'
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.volume hC)
    (Real.rpow_nonneg hm (-(N:ℝ)))
  have h₁ : 0 ≤ B * ((R/t)^3 * (M ^ (-(N:ℝ)) + L ^ (-(N:ℝ)))) := by positivity
  have h₂ : 0 ≤ C * (((t:ℝ)/R)^η + (R/t)^4 * (s:ℝ)^(-κ)) := by positivity
  have h₃ : 0 ≤ C * (R/t)^3 * L^(-(N:ℝ)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B+27*C))
  unfold loss
  linarith only [hv,h₁,h₂,h₃]

theorem base_cost (h : Admissible r c R s s M M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : loss η κ N R s s M M ≤ K) :
    C * (R/s)^3 * M^(-(N:ℝ)) + B*(1 + (R/s)^4*(s:ℝ)^(-κ)) ≤ B + (B+C)*K := by
  have hp := zero_lt_one.trans_le h.radius
  have hm := (by norm_num : (0:ℝ) ≤ 4).trans h.cutoff
  have h₁ : 0 ≤ B * ((R/s)^3 * M^(-(N:ℝ))) := by positivity
  have h₂ : 0 ≤ (B+C)*((s:ℝ)/R)^η := by positivity
  have h₃ : 0 ≤ C * ((R/s)^4 * (s:ℝ)^(-κ)) := by positivity
  have h₄ : 0 ≤ C * ((R/s)^3 * M^(-(N:ℝ))) := by positivity
  have he := mul_le_mul_of_nonneg_left hu (add_nonneg hB hC)
  unfold loss at he
  linarith only [h₁,h₂,h₃,h₄,he]

theorem Compare.weighted (hx : Compare ν A η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hr : Regime l ω δ τ) (hτ : τ ≤ l*η) (ht : τ ≤ (1-l)*κ - 4*l) :
    Weighted ν A l ω τ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((3+η)/ω)
  have hn := ((div_lt_iff₀' hr.cutoff_pos).mp hN).le
  obtain ⟨J,d,hJ,hd,hj⟩ := hx.bounded hη hκ
  obtain ⟨B,r,c,hB,hc,hfull⟩ := hx
  obtain ⟨C,hC,hcrop⟩ := crop ν A N
  obtain ⟨n,hn'⟩ := eventually_atTop.mp (hj.and hcrop)
  let K := 3 * (3:ℝ)^η + 16 * (1/2:ℝ)^(-κ)
  have hK : 0 ≤ K := by unfold K; positivity
  let F := max (J+(J+C)*K) ((B+27*C)*K)
  have hF : 0 ≤ F := le_max_of_le_left (by positivity)
  refine ⟨F,hF,?_⟩
  filter_upwards [eventual_admissible hr (max r (n:ℝ)) (lt_min hc hd),
    loss_bound hr hη hκ hτ ht hn, eventually_ge_atTop 1]
    with R ha hb hR S hs hs' ρ hi P hw T hT G hG
  have hp := zero_lt_one.trans_le hR
  have hg := mul_nonneg hw.nonneg (size_nonneg ν G)
  have h := ha S hs hs'
  have hns : n ≤ side l R := Nat.cast_le.mp ((le_max_right ..).trans h.large)
  have hnt : n ≤ side l S := hns.trans (Nat.cast_le.mp h.ordered)
  have hc₁ := (hn' _ hns).2 h.odd R _ h.cutoff h.fits ρ P hw T hT G hG
  have hc₂ := (hn' _ hnt).2 h.odd' R _ h.cutoff' h.fits' ρ P hw T hT G hG
  rw [abs_sub_comm] at hc₁ hc₂
  unfold variableCut
  constructor
  · have h₀ := ha R le_rfl (by linarith)
    have hs₀ := (hn' _ hns).1 h.odd R hR (h₀.small.trans (min_le_right ..)) ρ hi P hw T hT G hG
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hr.power.le)
    have ht' : loss η κ N R (side l R) (side l R) (cutoff l ω R) (cutoff l ω R) ≤ K :=
      (hb R le_rfl (by linarith)).trans (mul_le_of_le_one_right hK hpow)
    refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hc₁)).trans
      ((add_le_add_right hs₀ _).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((base_cost h₀ hJ.le hC ht').trans (le_max_left ..)) hg
  have hmove := hfull R _ _ _ _ (h.weaken (le_max_left ..) (min_le_left ..))
    ρ hi P hw T hT G hG
  rw [abs_sub_comm] at hc₁
  refine (abs_sub_le _ (full ν ρ A R (side l S) G) _).trans
    ((add_le_add hc₂ ((abs_sub_le _ (full ν ρ A R (side l R) G) _).trans
      (add_le_add hmove hc₁))).trans ?_)
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hg
  have hv := change_cost h hB hC (hb S hs hs')
  rw [← mul_assoc (B+27*C)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end StressTensor.Affine.Family
end
