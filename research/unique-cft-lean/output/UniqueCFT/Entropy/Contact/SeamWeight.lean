module

public import UniqueCFT.Entropy.Contact.SeamFactor
public import UniqueCFT.Entropy.Contact.SeamProjection
public import UniqueCFT.Entropy.Planar.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! For a small update within a larger one, a local multiplier converts
the fixed-vector equation to measurability of the large corrected
vector on the small exterior. The additional exterior factor cancels
without becoming a local operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m V F H C E I G : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {q p : α → ℝ}

theorem RecordBound.root (h : RecordBound μ m q) : RecordBound μ m (fun x => Real.sqrt (q x)) := by
  obtain ⟨K, hK⟩ := h.bound
  refine ⟨Real.continuous_sqrt.comp_aestronglyMeasurable h.measurable, Real.sqrt K, ?_⟩
  filter_upwards [hK] with x hx
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans hx)

private theorem half_factor {q p d e : ℝ} (hq : 0 < q) (hp : 0 < p)
    (h : q * d = p * e) :
    (Real.sqrt p)⁻¹ * Real.sqrt d = Real.sqrt e * (Real.sqrt q)⁻¹ := by
  have h₁ := (Real.sqrt_pos.mpr hq).ne'
  have h₂ := (Real.sqrt_pos.mpr hp).ne'
  have hh := congrArg Real.sqrt h
  rw [Real.sqrt_mul hq.le, Real.sqrt_mul hp.le] at hh
  field_simp
  linear_combination hh

private theorem cancel_exterior {a x y : α → ℂ}
    (ha : AEStronglyMeasurable[E] a μ) (hn : ∀ᵐ ω ∂μ, a ω ≠ 0)
    (he : y =ᵐ[μ] a * x) :
    AEStronglyMeasurable[E] x μ ↔ AEStronglyMeasurable[E] y μ := by
  refine ⟨fun h => (ha.mul h).congr he.symm, fun h => (ha.inv₀.mul h).congr ?_⟩
  filter_upwards [hn, he] with ω hω hy
  simp only [Pi.mul_apply, Pi.inv_apply, hy, inv_mul_cancel_left₀ hω]

variable [IsFiniteMeasure μ] [Fact (m ≤ m₀)]

variable (E) in
/-- This is a condition on an arbitrary vector, not an assertion that
the operator of multiplication by the correction is local. -/
def OutsideVector (q : α → ℝ) (x : Space m μ) : Prop :=
  AEStronglyMeasurable[E] (fun ω => ((Real.sqrt (q ω))⁻¹ : ℝ) * (x.val ω : ℂ)) μ

theorem NestedRecords.outside_iff (h : NestedRecords μ m V F H C E I G)
    (hq : RecordBound μ m q) (hp : RecordBound μ m p)
    (hq' : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ q ω) (hp' : ∀ᵐ ω ∂μ, 0 < p ω)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p)
    (x : Space m μ) :
    OutsideVector E q x ↔ OutsideVector E p (((hp.cond V).root.mono h.window).op x) := by
  have hm : m ≤ m₀ := Fact.out
  have hd := (hp.cond V).root
  let D := (hd.mono h.window).op
  obtain ⟨l, hl, hlq⟩ := hq'
  have he : ∀ᵐ ω ∂μ, 0 < μ[q | E] ω := by
    have ht := condExp_mono (m := E) (integrable_const l) (hq.integrable hm) hlq
    rw [condExp_const (h.exterior.trans hm)] at ht
    exact ht.mono fun _ hx => hl.trans_le hx
  let a := fun ω => (Real.sqrt (μ[q | E] ω) : ℂ)
  have ha : AEStronglyMeasurable[E] a μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hq.cond E).root.measurable
  have hn : ∀ᵐ ω ∂μ, a ω ≠ 0 :=
    he.mono fun _ hx => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  apply cancel_exterior ha hn
  filter_upwards [h.factor hm hq hp hr hs, hlq, hp', (hd.mono h.window).op_ae x]
    with ω hh hqω hpω hdω
  have hf := congrArg Complex.ofReal (half_factor (hl.trans_le hqω) hpω hh)
  simp only [Complex.ofReal_mul] at hf
  dsimp only [Pi.mul_apply, D, a]
  rw [hdω, ← mul_assoc, hf, mul_assoc]

theorem NestedRecords.fixedTest (h : NestedRecords μ m V F H C E I G)
    (hq : RecordBound μ m q) (hp : RecordBound μ m p)
    (hq' : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ q ω) (hp' : ∀ᵐ ω ∂μ, 0 < p ω)
    (hr : Reference μ V F H q) (hs : Reference μ C E I p)
    {T : VonNeumannAlgebra (Space m μ)}
    (hlocal : ∀ D ∈ readings m V μ, D ∈ T)
    {Q : Space m μ →L[ℂ] Space m μ} (hQ : Q ∈ T)
    (hfixed : ∀ x, Q x = x ↔ OutsideVector E p x) :
    FixedTest T (OutsideVector E q) := by
  let hd := (hp.cond V).root
  have hD := hlocal _ ⟨_,hd.mono h.window,hd.measurable,rfl⟩
  exact ⟨Q,hQ,_,hD,fun x => (h.outside_iff hq hp hq' hp' hr hs x).trans (hfixed _).symm⟩

end UniqueCFT.Entropy.Planar
end
