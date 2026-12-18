module

public import StressTensor.Affine.Comparison

/-! Uniform fixed-ratio bound. The ambient exterior test may change
with the observation radius. No cost depends on its support cardinality,
sign or sup norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {η κ r c R M L : ℝ}
    {s t : ℕ} {T : Finset Site} {G : SpinConfiguration → ℝ}

def BoundedFull (ν : CriticalState) (ρ : RealTest) (A : Tensor) (κ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R : ℝ, 1 ≤ R → (s:ℝ)/R ≤ c → ∀ T, Outside R T → ∀ G, SpinLocal T G →
      |full ν ρ A R s G| ≤ C * (1 + (R/s)^4*(s:ℝ)^(-κ)) * size ν G

def BoundedCut (ν : CriticalState) (ρ : RealTest) (A : Tensor) (κ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R M : ℝ, 1 ≤ R → (s:ℝ)/R ≤ c → 4 ≤ M → (s:ℝ)*M ≤ R/16 →
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
      |cut ν ρ A G R s M| ≤
        C * (1 + (R/s)^4*(s:ℝ)^(-κ) + (R/s)^3*M^(-(N:ℝ))) * size ν G

/-- The terminal odd width is in a fixed ratio to R. -/
theorem last_width (hs : Odd s) (hR : 0 < R) (hc : 0 < c) (h : (s:ℝ)/R ≤ c) :
    ∃ t : ℕ, Odd t ∧ s ≤ t ∧ (t:ℝ)/R ≤ c ∧ R/t ≤ 3/c := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near
    ((one_le_div hp).mpr ((div_le_iff₀ hR).mp h)) (show (1:ℝ)<3 by norm_num)
  have ht : 0 < (↑(3^n*s) : ℝ) := by push_cast; positivity
  refine ⟨3^n*s, ((by decide : Odd 3).pow).mul hs,
    Nat.le_mul_of_pos_left _ (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ hR]
    push_cast
    exact (le_div_iff₀ hp).mp hl
  rw [div_le_div_iff₀ ht hc]
  push_cast
  rw [pow_succ] at hu
  linarith only [(div_lt_iff₀ hp).mp hu]

/-- A frozen exterior reading extends by zero at all other radii. This
uses the same numerical comparison for every exterior test. -/
def frozen (ν : CriticalState) (ρ : RealTest) (A : Tensor) (G : SpinConfiguration → ℝ)
    (R : ℝ) (S : ℝ) (s : ℕ) (_ : ℝ) := if S = R then full ν ρ A S s G else 0

theorem FullComparison.short (h : FullComparison ν ρ A η κ) :
    ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧ c ≤ 1/64 ∧
      (∀ R u : ℝ, 0 < R → 0 < u → u/R ≤ c → u*(R/u)^(1/2:ℝ) ≤ R/16) ∧
      ∀ R T, Outside R T → ∀ G, SpinLocal T G →
        Short (frozen ν ρ A G R) (1/2) η κ (B * size ν G) r c := by
  obtain ⟨K,r,c,hK,hc,hcomp⟩ := h
  obtain ⟨a,ha,hac,_,hf⟩ := small_cutoff (by norm_num : (0:ℝ)<1/2) (by norm_num)
    (lt_min hc (by norm_num : (0:ℝ)<1/64))
  refine ⟨K,r,a,hK,ha,(le_min_iff.mp hac).2,fun R u hr hu he => (hf R u hr hu he).2,?_⟩
  intro R T ht G hg S s t M hS hs ho hr hst hq hu hM hm
  have hp := zero_lt_one.trans_le hS
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  have htp := hsp.trans_le hst
  have hG := size_nonneg ν G
  unfold frozen
  by_cases he : S = R
  · subst S
    have hs' := hf R s hp hsp ((div_le_div_of_nonneg_right hst hp.le).trans hu)
    have ht' := hf R t hp htp hu
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_right_comm K]
    refine (hcomp R s t _ M ⟨hS,hs,ho,hr,hst,hq,hu.trans (le_min_iff.mp hac).1,
      hs'.1, ht'.1.trans hM, hs'.2, hm⟩ T ht G hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ hG
    apply mul_le_mul_of_nonneg_left _ hK
    unfold geometric rigid
    exact add_le_add (le_mul_of_one_le_left (by positivity) (by norm_num))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hp.le hsp hst) _) (by positivity))
  rw [ite_eq_right he,ite_eq_right he,sub_self,abs_zero]
  unfold geometric rigid
  positivity

theorem FullComparison.bounded (h : FullComparison ν ρ A η κ)
    (hη : 0 < η) (hκ : 0 < κ) (hu : Rough ν ρ A) : BoundedFull ν ρ A κ := by
  obtain ⟨B,r,c,hB,hc,hc',hf,hshort⟩ := h.short
  obtain ⟨J,hJ,hj⟩ := hu
  obtain ⟨m,hm⟩ := eventually_atTop.mp hj
  have hfac := factor_pos hη
  refine ⟨J*(3/c)^3 + B*(3 + factor η), c, by positivity, hc, ?_⟩
  filter_upwards [eventually_ge_atTop m,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hsm hr hs R hR hsr T hT G hG
  have hp := zero_lt_one.trans_le hR
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  obtain ⟨t,ht,hst,ht',ht''⟩ := last_width hs hp hc hsr
  have htp : 0 < (t:ℝ) := by exact_mod_cast ht.pos
  have htt : 64 * (t:ℝ) ≤ R := by linarith only [(div_le_iff₀ hp).mp (ht'.trans hc')]
  have hg := size_nonneg ν G
  have hw := hm _ (hsm.trans hst) ht R htt T hT G hG
  have hfit := hf R t hp htp ht'
  have hh := (hshort R T hT G hG).compare hf (mul_nonneg hB hg) hη hκ
    hR hs ht hr (by exact_mod_cast hst) ht' le_rfl hfit
  simp [frozen] at hh
  rw [mul_right_comm B] at hh
  have hv := Real.rpow_le_one (div_nonneg htp.le hp.le)
    (ht'.trans (hc'.trans (by norm_num))) hη.le
  have he := (abs_sub_abs_le_abs_sub (full ν ρ A R s G)
    (full ν ρ A R t G)).trans (abs_sub_comm _ _).le
  have hz := add_le_add hh hw
  rw [← add_mul] at hz
  have ha := mul_le_mul_of_nonneg_left hv (show 0 ≤ B*(3 + factor η) by positivity)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hp.le htp.le) ht'' 3) hJ.le
  have hj' : 0 ≤ (J*(3/c)^3 + B*(1+factor η))*((R/s)^4*(s:ℝ)^(-κ)) := by positivity
  have hu' := hz.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ (J*(3/c)^3 + B*(3 + factor η))*(1 + (R/s)^4*(s:ℝ)^(-κ))
      by linarith only [ha,hb,hj']) hg)
  linarith only [hu',he]

theorem BoundedFull.cut (h : BoundedFull ν ρ A κ) (hc : CropBound ν A) :
    BoundedCut ν ρ A κ := by
  obtain ⟨J,c,hJ,hc',hj⟩ := h
  obtain ⟨K,hK,he⟩ := exists_exterior ν
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  intro N
  obtain ⟨B,hB,hb⟩ := hc N
  have hcost := cost_nonneg ρ hK.le
  refine ⟨J+cost ρ K * B,c,by positivity,hc',?_⟩
  filter_upwards [hj,hb,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hs hu hv ho R M hR hsm hM hm T hT G hG
  have hmp : 0 < M := by linarith
  have hsp : 0 < (s:ℝ) := by exact_mod_cast ho.pos
  have hp := zero_lt_one.trans_le hR
  have hv' : r ≤ R := by linarith only [hv, hm, mul_le_mul_of_nonneg_left hM hsp.le, hsp]
  have hx := crop_le (A := A) ρ hR hK.le (hr R hv') hT hG hmp.le hm
    (mul_nonneg hB (Real.rpow_nonneg hmp.le _)) (hu ho R M hM hm)
  have hg := size_nonneg ν G
  have hw := hs ho R hR hsm T hT G hG
  unfold Affine.cut
  rw [abs_sub_comm] at hx
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hx)).trans
    ((add_le_add_right hw _).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hg
  have h₁ : 0 ≤ J * ((R/s)^3*M^(-(N:ℝ))) := by positivity
  have h₂ : 0 ≤ cost ρ K * B * (1 + (R/s)^4*(s:ℝ)^(-κ)) := by positivity
  linarith only [h₁,h₂]

end StressTensor.Affine
end
