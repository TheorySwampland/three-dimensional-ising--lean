module

public import UniqueCFT.Lattice.Report.Response.Block.Target
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First moments of the joint spin and letter prediction error. The
finite conditional expectation is left inside the lattice integral
so that observable formulas can be integrated without changing laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {s n : ℕ} {r B t g : ℝ} {f : RealTest}
    {A : Type*} [Fintype A] {K : Site → Instrument A} {H : A → ℝ}

def absError (ν : CriticalState) (p : NormalizationTest) (s n : ℕ)
    (K : Site → Instrument A) (H : A → ℝ) (f : RealTest) (t : ℝ) :=
  ∫ σ, ((entries K n).kernel σ).mean
    (fun x => |t * U n f H x - target ν p (s*n) f σ|) ∂ν.val.toMeasure

theorem error_local (ν : CriticalState) (p : NormalizationTest) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (K : Site → Instrument A) (H : A → ℝ) (t : ℝ) (G : ℝ → ℝ) :
    SpinLocal ((entries K n).sites ∪ panel s n)
      (fun σ => ((entries K n).kernel σ).mean
        (fun x => G (t * U n f H x - target ν p (s*n) f σ))) := by
  intro σ τ h
  have he := (entries K n).kernel_eq (σ := σ) (τ := τ)
    (fun _ hi => h _ (Finset.mem_union_left _ hi))
  have ht := target_local ν p hs hn hr hf σ τ (fun _ hi => h _ (Finset.mem_union_right _ hi))
  simp only [he,ht]

theorem mean_abs_sq (q : Law A) (u : A → ℝ) :
    (q.mean (fun i => |u i|))^2 ≤ q.mean (fun i => (u i)^2) := by
  let m := q.mean (fun i => |u i|)
  have h : 0 ≤ q.mean (fun i => (u i)^2 - 2*m*|u i| + m^2) := by
    apply q.mean_nonneg
    intro i
    nlinarith only [sq_nonneg (m - |u i|), sq_abs (u i)]
  rw [Law.mean_add, Law.mean_sub, Law.mean_const_mul, Law.mean_const] at h
  change 0 ≤ q.mean (fun i => (u i)^2) - 2*m*m + m^2 at h
  change m^2 ≤ _
  linarith only [h]

theorem abs_of_square (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) (hb : 0 ≤ B)
    (he : squareError ν p s n K H f t ≤ B^2) :
    absError ν p s n K H f t ≤ B := by
  have hl := error_local ν p hs hn hr hf K H t (fun z => |z|)
  have hu := error_local ν p hs hn hr hf K H t (fun z => z^2)
  unfold absError
  apply le_trans (integral_mono (hl.integrable ν.val) (hl.abs.integrable ν.val)
    (fun σ => le_abs_self _))
  apply Observation.integral_abs_le_of_sq (hl.memLp_two ν.val) hb
  exact (integral_mono (hl.square.integrable ν.val) (hu.integrable ν.val)
    (fun σ => mean_abs_sq _ _)).trans he

private theorem change_le (hg : 0 < g) (ht : 0 < t) (hm : t ≤ 2*g) (u v : ℝ) :
    |t*u - v| ≤ 2*|g*u - v| + |t/g - 1| * |v| := by
  have ha := (div_le_iff₀ hg).mpr hm
  rw [show t*u - v = (t/g)*(g*u - v) + (t/g - 1)*v by field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (div_pos ht hg)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) _

theorem abs_change (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) (hg : 0 < g)
    (ht : 0 < t) (hm : t ≤ 2*g) (K : Site → Instrument A) (H : A → ℝ) :
    absError ν p s n K H f t ≤ 2 * absError ν p s n K H f g +
      |t/g - 1| * ∫ σ, |target ν p (s*n) f σ| ∂ν.val.toMeasure := by
  have ha := error_local ν p hs hn hr hf K H t (fun z => |z|)
  have hb := ((error_local ν p hs hn hr hf K H g (fun z => |z|)).integrable ν.val).const_mul 2
  have hc := ((target_local ν p hs hn hr hf).abs.integrable ν.val).const_mul |t/g - 1|
  unfold absError
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hb hc]
  apply integral_mono (ha.integrable ν.val) (hb.add hc)
  intro σ
  have h := ((entries K n).kernel σ).mean_mono
    (fun x => change_le hg ht hm (U n f H x) (target ν p (s*n) f σ))
  rw [Law.mean_add, Law.mean_const_mul, Law.mean_const] at h
  exact h

end UniqueCFT.Report.Response.Block
end
