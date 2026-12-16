module

public import UniqueCFT.Lattice.Report.Response.Block.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passage from the axial two-point unit to the fixed physical variance
unit. The reference gain is common to all tests in the same block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing Filter QFTModel.Ising3D
open scoped Classical Topology

/-- The hypotheses on a conditional letter law at the fine scale. -/
structure ReportAt {A : Type*} [Fintype A] (ν : CriticalState) (L : Functional) (s : ℕ)
    (K : Site → Instrument A) (H : A → ℝ) (c : ℝ) : Prop where
  width : 0 < s
  stationary : Stationary s K H
  sites : (K 0).sites ⊆ box s
  score : ∀ i, |H i| ≤ 1
  centered : (∫ σ, reading K H σ ∂ν.val.toMeasure) = 0
  lower : c ≤ coefficient ν L s (reading K H)

variable {A : Type*} [Fintype A] {ν : CriticalState} {L : Functional} {s n : ℕ}
    {K : Site → Instrument A} {H : A → ℝ} {f : RealTest} {p : NormalizationTest}
    {r c B M D : ℝ}

/-- The actual fixed-probe standard deviation. -/
def unit (ν : CriticalState) (p : NormalizationTest) (m : ℕ) :=
  normalization ν p (m:ℝ)⁻¹

def target (ν : CriticalState) (p : NormalizationTest) (m : ℕ) (f : RealTest)
    (σ : SpinConfiguration) := normalizedMagnetization ν p (m:ℝ)⁻¹ σ f

def referenceGain (ν : CriticalState) (p : NormalizationTest) (L : Functional)
    (s n : ℕ) (K : Site → Instrument A) (H : A → ℝ) :=
  arm ν s / (coefficient ν L s (reading K H) * unit ν p (s*n))

def changeFactor (ν : CriticalState) (p : NormalizationTest) (L : Functional)
    (s n : ℕ) (K : Site → Instrument A) (H : A → ℝ) :=
  arm ν (s*n) / (coefficient ν L s (reading K H) * unit ν p (s*n))

theorem unit_bound (ν : CriticalState) (p : NormalizationTest) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      0 < unit ν p (s*n) ∧ (arm ν (s*n))^2 ≤ D * (unit ν p (s*n))^2 := by
  obtain ⟨_,_,hu⟩ := normalization_bounds ν p
  obtain ⟨D,hd,h⟩ := Sharp.exists_axial_normalization ν p
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually (hu.and h))
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn s hs
  obtain ⟨hp,hc⟩ := hm (s*n) (hn.trans (Nat.le_mul_of_pos_left _ hs))
  rw [one_div,inv_inv,Nat.floor_natCast] at hc
  exact ⟨hp.1, (arm_sq ν (s*n)).trans_le hc⟩

theorem ReportAt.positive (h : ReportAt ν L s K H c) (hc : 0 < c)
    (hu : 0 < unit ν p (s*n)) : 0 < referenceGain ν p L s n K H :=
  div_pos (arm_pos ν _) (mul_pos (hc.trans_le h.lower) hu)

theorem ReportAt.factor_sq (h : ReportAt ν L s K H c) (hc : 0 < c) (hd : 0 < D)
    (hu : 0 < unit ν p (s*n)) (hb : (arm ν (s*n))^2 ≤ D * (unit ν p (s*n))^2) :
    changeFactor ν p L s n K H ^ 2 ≤ D / c^2 := by
  have hp := hc.trans_le h.lower
  rw [changeFactor,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
  exact (mul_le_mul hb (pow_le_pow_left₀ hc.le h.lower 2) (sq_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem ReportAt.change (h : ReportAt ν L s K H c) (hc : 0 < c)
    (hu : 0 < unit ν p (s*n)) (f : RealTest) (σ : SpinConfiguration) (x : Table n A) :
    referenceGain ν p L s n K H * U n f H x - target ν p (s*n) f σ =
      changeFactor ν p L s n K H * tableDefect ν L s n f K H σ x := by
  have hp := hc.trans_le h.lower
  have hv := arm_pos ν (s*n)
  have he : target ν p (s*n) f σ = (unit ν p (s*n))⁻¹ * rawMagnetization ((s*n:ℕ):ℝ)⁻¹ σ f := rfl
  rw [he]
  unfold referenceGain changeFactor tableDefect field
  field_simp
  rfl

def squareError (ν : CriticalState) (p : NormalizationTest) (s n : ℕ)
    (K : Site → Instrument A) (H : A → ℝ) (f : RealTest) (t : ℝ) :=
  ∫ σ, ((entries K n).kernel σ).mean
    (fun x => (t * U n f H x - target ν p (s*n) f σ)^2) ∂ν.val.toMeasure

theorem Parameter.normalized (P : Parameter ν L) (h : Magnetic ν L M)
    (hw : WindowBound ν B) (hb : 0 < B) (hc : 0 < c) (hd : 0 < D)
    (hu : 0 < unit ν p (s*n)) (hv : (arm ν (s*n))^2 ≤ D * (unit ν p (s*n))^2)
    (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (hk : ReportAt ν L s K H c) :
    squareError ν p s n K H f (referenceGain ν p L s n K H) ≤
      D / c^2 * P.tableConstant B M f * (n:ℝ)^(-P.exponent) := by
  have he := P.table_bound h hw hb hk.width hn hr hf hk.stationary hk.sites hk.score hk.centered
  unfold squareError
  simp_rw [hk.change hc hu,mul_pow,Law.mean_const_mul,integral_const_mul]
  rw [mul_assoc (D / c^2)]
  exact mul_le_mul (hk.factor_sq hc hd hu hv) he
    (integral_nonneg fun σ => Law.mean_nonneg _ (fun _ => sq_nonneg _)) (by positivity)

end UniqueCFT.Report.Response.Block
end
