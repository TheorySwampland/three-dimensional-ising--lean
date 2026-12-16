module

public import UniqueCFT.Lattice.Report.Response.Block.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first discrete averaging step, with the actual random letters.
The mean-square error includes all private randomness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Seam (cell)
open scoped Classical

variable {A : Type*} [Fintype A] {ν : CriticalState} {L : Functional} {s n : ℕ}
    {K : Site → Instrument A} {H : A → ℝ} {f : RealTest} {r B M : ℝ}

theorem defect_local (ν : CriticalState) (L : Functional) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    {F : SpinConfiguration → ℝ} (hF : SpinLocal (box s) F) :
    SpinLocal (((cell n 0).biUnion fun i => Grid.translate (s • i) (box s)) ∪ panel s n)
      (defect ν L s n f F) := by
  intro σ τ h
  have hv := sample_local s (cell n 0) (weight n f) hF σ τ
    (fun _ hi => h _ (Finset.mem_union_left _ hi))
  have he := field_local ν hs hn hr hf σ τ (fun _ hi => h _ (Finset.mem_union_right _ hi))
  rw [defect,defect,hv,he]

namespace Parameter

variable (P : Parameter ν L)

theorem noise_bound (hs : 0 < s) (hn : 0 < n) :
    coarseFactor ν s n ^ 2 * (n : ℝ)^3 ≤ P.K * (n : ℝ)^(-P.exponent) := by
  have he := P.axial s 1 n hs zero_lt_one hn
  rw [mul_one,Nat.cast_one,one_pow,one_mul] at he
  have hp := axial_pos ν (s*n)
  have hk := P.hk
  rw [coarseFactor_sq]
  calc
    _ ≤ (P.K * ((n:ℝ)^2 * axialCorrelation ν (s*n))) / ((n:ℝ)^6 * axialCorrelation ν (s*n)) *
        (n:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity)) (by positivity)
    _ = P.K * (n:ℝ)^(-(1:ℝ)) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hn) (neg_le_neg (P.exponent_le.trans (by norm_num)))) hk.le

def tableConstant (B M : ℝ) (f : RealTest) :=
  P.K * (2 * supBound f)^2 + P.windowConstant B M f

theorem tableConstant_nonneg (hb : 0 < B) (M : ℝ) (f : RealTest) :
    0 ≤ P.tableConstant B M f :=
  add_nonneg (mul_nonneg P.hk.le (sq_nonneg _)) (P.windowConstant_nonneg hb _ _)

theorem table_bound (h : Magnetic ν L M) (hw : WindowBound ν B) (hb : 0 < B)
    (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (hk : Stationary s K H) (hK : (K 0).sites ⊆ box s) (hH : ∀ i, |H i| ≤ 1)
    (hc : (∫ σ, reading K H σ ∂ν.val.toMeasure) = 0) :
    (∫ σ, ((entries K n).kernel σ).mean (fun x => (tableDefect ν L s n f K H σ x)^2)
        ∂ν.val.toMeasure) ≤ P.tableConstant B M f * (n:ℝ)^(-P.exponent) := by
  have hF := reading_local hK H
  have hi := (table_local ν L hs hn hr hf K H).integrable ν.val
  have hj := (defect_local ν L hs hn hr hf hF).square.integrable ν.val
  have hv := P.defect_bound h hw hb hs hn hr hf hF hc zero_lt_one (reading_second ν K hH)
  have hn' := mul_le_mul_of_nonneg_right (P.noise_bound hs hn) (sq_nonneg (2*supBound f))
  have he := integral_mono hi ((integrable_const _).add hj) (table_at_spin ν L n f hk hH)
  apply he.trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
  rw [← mul_assoc]
  exact (add_le_add hn' hv).trans_eq (by unfold tableConstant; ring)

end Parameter

end UniqueCFT.Report.Response.Block
end
