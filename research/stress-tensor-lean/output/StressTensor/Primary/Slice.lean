module

public import StressTensor.Primary.Similarity
public import StressTensor.Primary.Baire

/-! At a center of radius s use the relative aperture t. Both magnetic
points are then exactly s times a fixed vector when t is fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open UniqueCFT.Kelvin (inv inv_bijective inv_eq_zero inv_inv)
open scoped Topology

variable {k m : ℕ} {Δ c : ℝ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {p e f : Point 2} {r : ℝ} {Q : Tensor}

variable {s t : ℝ} {u v : Point 2}

def reading (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (u e : Point 2) (s t : ℝ) : ℝ :=
  pair Δ K x y A (s • u) e (s*t)

theorem Regular.head_cont (hr : Regular K) (h : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) (H : Tensor) :
    ContinuousAt (fun z => head K x y A z H) p := by
  have hc : Continuous (fun z => ((Fin.cons z x : Config 2 (k+1)),y)) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    cases i using Fin.cases
    · exact continuous_id
    exact continuous_const
  exact (hr (k+1) m (Fin.cons H A) (Fin.cons p x,y) h).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,head_eventually h⟩)

theorem Regular.pair_cont (hr : Regular K) (hs : 0 < s) (ht : 0 < t)
    (h₁ : IsSeparated (Fin.cons (s • u + (s*t) • e) x) y)
    (h₂ : IsSeparated (Fin.cons (s • u - (s*t) • e) x) y) (he : radius e = 1)
    (A : Fin k → Tensor) (Δ : ℝ) :
    ContinuousAt (fun a => reading Δ K x y A u e a t) s := by
  let l (a : ℝ) := a • u + (a*t) • e
  let r (a : ℝ) := a • u - (a*t) • e
  let q (a : ℝ) : Config 2 (m+2) := Fin.cons (l a) (Fin.cons (r a) y)
  have hl : Continuous l := by unfold l; fun_prop
  have hr' : Continuous r := by unfold r; fun_prop
  have hq : Continuous q := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact hl
    | succ j =>
      cases j using Fin.cases
      · exact hr'
      exact continuous_const
  have hh : IsSeparated x (q s) :=
    separated_magnetic_pair h₁ h₂ (ends_distinct he _ (mul_pos hs ht))
  have hh' : ∀ᶠ a in 𝓝 s, IsSeparated x (q a) := by
    filter_upwards [(hl.tendsto s).eventually (head_eventually h₁),
      (hr'.tendsto s).eventually (head_eventually h₂),Ioi_mem_nhds hs] with a hal har ha
    exact separated_magnetic_pair hal har (ends_distinct he _ (mul_pos ha ht))
  have hc : ContinuousAt (fun a => K k (m+2) x (q a) A) s :=
    (hr k (m+2) A (x, q s) hh).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk hq).continuousAt,hh'⟩)
  have ht' : ContinuousAt (fun a => (2 * (a*t))^(2*Δ)) s :=
    (continuousAt_const.mul (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl ((mul_pos zero_lt_two (mul_pos hs ht)).ne'))
  exact (ht'.mul hc).sub continuousAt_const

theorem Regular.reading (hr : Regular K) (hs : 0 < s)
    (h : IsSeparated (Fin.cons (s • u) x) y) (he : radius e = 1)
    (A : Fin k → Tensor) (Δ : ℝ) : SliceContinuous (reading Δ K x y A u e) s := by
  have hl : Continuous (fun z : ℝ × ℝ => z.1 • u + (z.1*z.2) • e) := by fun_prop
  have hr' : Continuous (fun z : ℝ × ℝ => z.1 • u - (z.1*z.2) • e) := by fun_prop
  have h₁ := hl.tendsto (s,0)
  have h₂ := hr'.tendsto (s,0)
  simp only [mul_zero, zero_smul, add_zero, sub_zero] at h₁ h₂
  filter_upwards [h₁.eventually (head_eventually h),h₂.eventually (head_eventually h),
    (continuous_fst.tendsto (s,(0:ℝ))).eventually (Ioi_mem_nhds hs)] with z hz₁ hz₂ hz ht
  exact hr.pair_cont hz ht hz₁ hz₂ he A Δ

theorem Fusion.at_scale (hf : Fusion Δ K c) (hs : 0 < s)
    (h : IsSeparated (Fin.cons (s • u) x) y) (he : radius e = 1) (hv : radius v = 1)
    (hd : e ⬝ᵥ v = 0) (A : Fin k → Tensor) :
    Tendsto (same (reading Δ K x y A u e) (reading Δ K x y A u v) s)
      (𝓝[>] 0) (𝓝 (s^3 * (c * head K x y A (s • u) (shear e v)))) := by
  have ht := (hf x y _ h A _ _ he hv hd).comp (UniqueCFT.tendsto_pos_mul_zero hs)
  refine (ht.const_mul (s^3)).congr fun t => ?_
  simp only [Function.comp_apply, same, reading, mul_pow]
  field_simp

theorem Small.at_scale (hz : Small Δ K) (hS : Similar Δ K k) (hs : 0 < s)
    (h : IsSeparated (Fin.cons (s • u) x) y) (he : radius e = 1) (A : Fin k → Tensor) :
    Tendsto (fun t => reading Δ K x y A u e s t / t) (𝓝[>] 0) (𝓝 0) := by
  have hd := head_translate h (-(s • u))
  rw [add_neg_cancel] at hd
  have hh := (hz _ _ hd A e he).comp (UniqueCFT.tendsto_pos_mul_zero hs)
  have hh' := hh.const_mul s
  rw [mul_zero] at hh'
  refine hh'.congr' ?_
  filter_upwards [(UniqueCFT.tendsto_pos_mul_zero hs).eventually
    (hS.pair_eq h A he (show (1:Tensor).transpose * 1 = 1 by simp) (-(s • u)) one_pos)] with t ht
  simp only [move, Function.comp_def, one_mulVec, one_smul, transform_id, add_neg_cancel,
    factor, Real.one_rpow, one_mul, pair_zero] at ht
  simp only [Function.comp_apply, ht, reading]
  field_simp

end StressTensor.Primary
end
