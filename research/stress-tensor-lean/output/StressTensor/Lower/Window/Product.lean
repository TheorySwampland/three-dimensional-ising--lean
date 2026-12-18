module

public import StressTensor.Lower.Vector
public import StressTensor.Joint.Spin.Test
import UniqueCFT.Lattice.Signed.CombinationLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import IsingI.Moments

/-! Products of two fixed compact probes converge strongly on the magnetic
coupling. The two test functions are allowed to agree. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Window

open MeasureTheory Filter UniqueCFT.Transfer UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {Δ : ℝ} {f g : RealTest}

private theorem square_diff (x y : ℝ) :
    ‖x^2 - y^2‖ ≤ ‖(4 : ℝ) * (Real.sinh x - Real.sinh y)‖ := by
  have h₁ : Monotone (fun x : ℝ => 4 * Real.sinh x - x^2) := by
    refine monotone_of_deriv_nonneg ((Real.differentiable_sinh.const_mul 4).sub
      (differentiable_id.pow 2)) fun x => ?_
    change 0 ≤ deriv ((fun y : ℝ => 4 * Real.sinh y) - (fun y : ℝ => y)^2) x
    rw [(((Real.hasDerivAt_sinh x).const_mul 4).sub ((hasDerivAt_id' x).pow 2)).deriv,
      Real.cosh_eq]
    norm_num
    linarith only [Real.add_one_le_exp x,Real.exp_pos (-x)]
  have h₂ : Monotone (fun x : ℝ => 4 * Real.sinh x + x^2) := by
    refine monotone_of_deriv_nonneg ((Real.differentiable_sinh.const_mul 4).add
      (differentiable_id.pow 2)) fun x => ?_
    change 0 ≤ deriv ((fun y : ℝ => 4 * Real.sinh y) + (fun y : ℝ => y)^2) x
    rw [(((Real.hasDerivAt_sinh x).const_mul 4).add ((hasDerivAt_id' x).pow 2)).deriv,
      Real.cosh_eq]
    norm_num
    linarith only [Real.add_one_le_exp (-x),Real.exp_pos x]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  rcases le_total x y with h|h
  · have hh := neg_le_abs (4 * (Real.sinh x - Real.sinh y))
    constructor <;> linarith only [h₁ h,h₂ h,hh]
  have hh := le_abs_self (4 * (Real.sinh x - Real.sinh y))
  constructor <;> linarith only [h₁ h,h₂ h,hh]

private theorem square_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {u : Lp ℝ 2 P} (hm : Measurable X)
    (hu : u =ᵐ[P] fun ω => Real.sinh (X ω)) : MemLp (fun ω => X ω ^ 2) 2 P := by
  refine ((Lp.memLp u).const_mul 4).norm.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hu] with ω h
  rw [h]
  simpa only [Real.sinh_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using square_diff (X ω) 0

theorem square_limit (w : Realization ν p a μ) (hf : HasCompactSupport ⇑f) :
    ∃ (u : ℕ → Lp ℝ 2 (law μ)) (v : Lp ℝ 2 μ.toMeasure),
      (∀ n, u n =ᵐ[law μ] fun ω => (w.field n ω f)^2) ∧
      (v =ᵐ[μ.toMeasure] fun φ => (φ f)^2) ∧ Tendsto u atTop (𝓝 (bulkMap μ v)) := by
  obtain ⟨s,t,hs,ht,hlim⟩ := w.sinh_limit f hf
  have hm : Measurable (fun φ : TemperedField => φ f) := (continuous_eval_const f).measurable
  have hx (n : ℕ) := square_mem (hm.comp (w.measurable_field n)) (hs n)
  have hy := square_mem hm ht
  let u n := (hx n).toLp _
  let v := hy.toLp _
  have hu (n : ℕ) : u n =ᵐ[law μ] fun ω => (w.field n ω f)^2 := (hx n).coeFn_toLp
  have hv : v =ᵐ[μ.toMeasure] fun φ => (φ f)^2 := hy.coeFn_toLp
  have hv' : bulkMap μ v =ᵐ[law μ] fun ω => (ω.1 f)^2 :=
    (Lp.coeFn_compMeasurePreserving v (limit_law μ)).trans
      ((limit_law μ).quasiMeasurePreserving.ae_eq_comp hv)
  have ht' : bulkMap μ t =ᵐ[law μ] fun ω => Real.sinh (ω.1 f) :=
    (Lp.coeFn_compMeasurePreserving t (limit_law μ)).trans
      ((limit_law μ).quasiMeasurePreserving.ae_eq_comp ht)
  refine ⟨u,v,hu,hv,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have he := tendsto_iff_norm_sub_tendsto_zero.mp (hlim.const_smul (4 : ℝ))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
  rw [← smul_sub]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (u n) (bulkMap μ v), Lp.coeFn_sub (s n) (bulkMap μ t),
    Lp.coeFn_smul (4 : ℝ) (s n - bulkMap μ t),
    hu n,hv',hs n,ht'] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₃, Pi.smul_apply, h₂, Pi.sub_apply, Pi.sub_apply, h₄, h₅, h₆, h₇]
  exact square_diff _ _

theorem pair_limit (w : Realization ν p a μ) (hm : Magnetic μ Δ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∃ u : ℕ → Lp ℝ 2 (law μ),
      (∀ n, u n =ᵐ[law μ] fun ω => w.field n ω f * w.field n ω g) ∧
      Tendsto u atTop (𝓝 (bulkMap μ (hm.vector f g))) := by
  obtain ⟨s,t,hs,ht,hlim⟩ := square_limit (f := f+g) w (hf.add hg)
  obtain ⟨q,r,hq,hr,hlim'⟩ := square_limit (f := f-g) w (hf.sub hg)
  let m := (4 : ℝ)⁻¹
  refine ⟨fun n => m • (s n - q n), fun n => ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul m (s n - q n), Lp.coeFn_sub (s n) (q n),
      hs n, hq n] with ω h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, map_add, map_sub, smul_eq_mul]
    unfold m
    ring
  have h : hm.vector f g = m • (t-r) := by
    apply Lp.ext
    filter_upwards [hm.vector_ae f g,Lp.coeFn_smul m (t-r),Lp.coeFn_sub t r,
      ht,hr] with ω h₀ h₁ h₂ h₃ h₄
    rw [h₀,h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,map_add,map_sub,smul_eq_mul]
    unfold m
    ring
  rw [h,map_smul,map_sub]
  exact (hlim.sub hlim').const_smul m

def probes (z : ℝ → NormalizationFactor) (b : ℝ) (f g : RealTest) (σ : SpinConfiguration) : ℝ :=
  ((z b : ℝ) * rawMagnetization b σ f) * ((z b : ℝ) * rawMagnetization b σ g)

/-- The common change of field unit is squared for the two magnetic slots. -/
theorem physical_pair (w : Realization ν p a μ) (hm : Magnetic μ Δ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∃ u : ℕ → Lp ℝ 2 (law μ),
      (∀ᶠ n in atTop, u n =ᵐ[law μ] fun ω => probes z (a n) f g (w.spin n ω)) ∧
      Tendsto u atTop (𝓝 (bulkMap μ ((Joint.probeScale η p)^2 • hm.vector f g))) := by
  obtain ⟨u,hu,ht⟩ := pair_limit w hm hf hg
  let d (n : ℕ) := (z (a n) : ℝ) * normalization ν p (a n)
  have hd : Tendsto d atTop (𝓝 (Joint.probeScale η p)) :=
    (UniqueCFT.full_weak_limit_scale hl hn p).2.comp
      (tendsto_nhdsWithin_iff.mpr ⟨w.limit.1.2, Eventually.of_forall w.limit.1.1⟩)
  refine ⟨fun n => (d n)^2 • u n, ?_, ?_⟩
  · filter_upwards [IsingI.eventually_normalization_pos ν p w.limit.1] with n hp
    filter_upwards [hu n,Lp.coeFn_smul ((d n)^2) (u n)] with ω h₁ h₂
    rw [h₂,Pi.smul_apply,h₁]
    simp only [d,Realization.field,normalizedMagnetization,smul_apply,smul_eq_mul,probes]
    field_simp
  rw [map_smul]
  exact (hd.pow 2).smul ht

end StressTensor.Lower.Window
end
