module

public import StressTensor.IsingIII.RealTime.Chain.Word
public import UniqueCFT.Field.Ordered.Definition
import Mathlib.Tactic.Ring

/-! Finite products before and after magnetic prediction. The raw
product only needs the field moments, with no pointwise bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace)
open RealTime.Chain (bundle bundle_cap packet_cap)
open Joint.Probe (packet packet_ae packet_local)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ) (c : ℝ)

/-- Apply the unit conversion once per magnetic letter. -/
def scaledProduct (f : Fin n → RealTest) : Ambient μ :=
  c ^ n • (field_product_memLp hμ f).toLp _

theorem scaledProduct_ae (f : Fin n → RealTest) :
    scaledProduct hμ c f =ᵐ[μ.toMeasure] fun ω => c ^ n * ∏ i, ω (f i) := by
  filter_upwards [Lp.coeFn_smul (c ^ n) ((field_product_memLp hμ f).toLp _),
    (field_product_memLp hμ f).coeFn_toLp] with ω hs he
  rw [scaledProduct, hs, Pi.smul_apply, smul_eq_mul, he]

theorem scaledProduct_local {U : Set (Point 2)} {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hu : ∀ i, tsupport ⇑(f i) ⊆ U) :
    scaledProduct hμ c f ∈ localSpace μ U := by
  have hm : Measurable[localField U] (fun ω : TemperedField => c ^ n * ∏ i, ω (f i)) :=
    measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => measurable_eval (hf i) (hu i))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hm.aestronglyMeasurable.congr (scaledProduct_ae hμ c f).symm)

/-- Each approximating letter is eventually uniformly bounded. An
independent bound may be used at each slot. -/
theorem tendsto_bundle {Y : ℕ → Fin n → Ambient μ} {F : Fin n → Ambient μ}
    (ht : ∀ i, Tendsto (fun k => Y k i) atTop (𝓝 (F i)))
    (hb : ∀ i, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ᵐ ω ∂μ.toMeasure, |Y k i ω| ≤ B)
    (hf : ∀ i, Joint.Capped (μ := μ) (F i)) :
    Tendsto (fun k => bundle (η := μ) (Y k)) atTop (𝓝 (bundle (η := μ) F)) := by
  induction n with
  | zero => simp only [bundle, tendsto_const_nhds]
  | succ n ih =>
    obtain ⟨B,hB⟩ := hb 0
    have hh := ih (Y := fun k i => Y k i.succ) (F := fun i => F i.succ)
      (fun i => ht i.succ) (fun i => hb i.succ) (fun i => hf i.succ)
    simp only [bundle]
    exact Joint.Probe.packet_tendsto (ht 0) hh hB (hf 0)
      (bundle_cap (f := fun i : Fin n => F i.succ) fun i => hf i.succ)

/-- The slot projection is taken onto a region containing every other
letter, both before and after prediction. -/
theorem exchange_scaledProduct {f : Fin n → RealTest} {F Y : Fin n → Ambient μ}
    {U : Fin n → Set (Point 2)}
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hs : ∀ i j, i ≠ j → tsupport ⇑(f j) ⊆ U i)
    (hae : ∀ i, F i =ᵐ[μ.toMeasure] fun ω => c * ω (f i))
    (hp : ∀ i, Y i = (space μ (U i)).starProjection (F i))
    (hY : ∀ i, Joint.Capped (μ := μ) (Y i))
    (hl : ∀ i j, i ≠ j → Y j ∈ localSpace μ (U i))
    {T : Ambient μ} (hT : Joint.Capped (μ := μ) T) (ht : ∀ i, T ∈ localSpace μ (U i)) :
    ⟪T, scaledProduct hμ c f⟫ = ⟪T, bundle (η := μ) Y⟫ := by
  induction n generalizing T with
  | zero =>
    apply congrArg (inner ℝ T)
    apply Lp.ext
    refine (scaledProduct_ae hμ c f).trans ?_
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one, bundle]
    exact (Lp.coeFn_const 2 μ.toMeasure (1 : ℝ)).symm
  | succ n ih =>
    let g : Fin n → RealTest := fun i => f i.succ
    let H := scaledProduct hμ c g
    let Z := bundle (η := μ) (fun i : Fin n => Y i.succ)
    have htail : H =ᵐ[μ.toMeasure] fun ω => c ^ n * ∏ i : Fin n, ω (f i.succ) :=
      scaledProduct_ae hμ c g
    have hH : H ∈ localSpace μ (U 0) :=
      scaledProduct_local hμ c (fun i => hf i.succ)
        (fun i => hs 0 i.succ (Fin.succ_ne_zero _).symm)
    have hTH : packet (μ := μ) T H ∈ space μ (U 0) :=
      packet_local hT (ht 0) hH
    have ih' : ⟪packet (μ := μ) T (Y 0), H⟫ = ⟪packet (μ := μ) T (Y 0), Z⟫ :=
      ih (f := g) (F := fun i => F i.succ) (Y := fun i => Y i.succ) (U := fun i => U i.succ)
        (fun i => hf i.succ) (fun i j hij => hs _ _ (Fin.succ_injective _ |>.ne hij))
        (fun i => hae i.succ) (fun i => hp i.succ) (fun i => hY i.succ)
        (fun i j hij => hl _ _ (Fin.succ_injective _ |>.ne hij))
        (packet_cap hT (hY 0)) (fun i =>
          packet_local hT (ht i.succ) (hl i.succ 0 (Fin.succ_ne_zero _)))
    calc
      ⟪T, scaledProduct hμ c f⟫ = ⟪packet (μ := μ) T H, F 0⟫ := by
        rw [L2.inner_def, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [scaledProduct_ae hμ c f, packet_ae hT H, hae 0, htail]
          with ω he hp' h₀ hg
        rw [Real.inner_apply, Real.inner_apply, he, hp', h₀, Fin.prod_univ_succ, pow_succ, hg]
        ring
      _ = ⟪packet (μ := μ) T H, Y 0⟫ := by
        rw [hp, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hTH]
      _ = ⟪packet (μ := μ) T (Y 0), H⟫ := by
        rw [L2.inner_def, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [packet_ae hT H, packet_ae hT (Y 0)] with ω he he'
        rw [Real.inner_apply, Real.inner_apply, he, he']
        ring
      _ = ⟪packet (μ := μ) T (Y 0), Z⟫ := ih'
      _ = ⟪T, bundle (η := μ) Y⟫ := by
        change _ = ⟪T, packet (μ := μ) (Y 0) Z⟫
        rw [L2.inner_def, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [packet_ae hT (Y 0), packet_ae (hY 0) Z] with ω he he'
        rw [Real.inner_apply, Real.inner_apply, he, he']
        ring

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
