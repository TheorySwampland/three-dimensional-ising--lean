module

public import UniqueCFT.Lattice.Report.Speed.Brook
import Mathlib.Tactic.Linarith

/-! The gain in the certified physical update varies with the fine
specification at a rate proportional to the calibration volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open Instrument (entry region)
open scoped Classical

namespace Speed

theorem dist_of_log {u v b d : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ b) (hv' : v ≤ b)
    (h : dist (log u) (log v) ≤ d) : dist u v ≤ b*d := by
  have hd := dist_nonneg.trans h
  rw [Real.dist_eq,abs_sub_le_iff] at h ⊢
  have hh {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ b) (he : log x - log y ≤ d) :
      x - y ≤ b*d := by
    have hl := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at hl
    have he' := mul_le_mul_of_nonneg_left hl hx.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at he'
    exact le_trans (by linarith only [he',mul_le_mul_of_nonneg_left he hx.le])
      (mul_le_mul_of_nonneg_right hx' hd)
  exact ⟨hh hu hv hu' h.1,hh hv hu hv' h.2⟩

end Speed

namespace Protocol.Certified

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t d n : ℕ} {W : Allowed P s} {U : Allowed P t} {a : P.menu.A} {δ : ℝ}
    (C : P.Certified d n)

include C in
theorem log_second_dist (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (b : P.menu.A) :
    dist (log (GainData.second p P.menu.mark (fun _ => b) (W.data d n b)))
      (log (GainData.second p P.menu.mark (fun _ => b) (U.data d n b))) ≤
      (Report.buffer d n).card * (2*δ) := by
  exact Speed.log_dist_mean
    (p := region W.conditional (Report.buffer d n) (fun _ => b) (fun _ => b))
    (q := region U.conditional (Report.buffer d n) (fun _ => b) (fun _ => b))
    (Allowed.log_region_dist h _ _ _)
    (f := squareReading p P.menu.mark d n) (fun _ => sq_nonneg _)
    (C.second s W b) (C.second t U b)

include C in
theorem log_gain_dist (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (b : P.menu.A) :
    dist (log (W.automatic d n b)) (log (U.automatic d n b)) ≤ (Report.buffer d n).card * δ := by
  have hs := C.log_second_dist h b
  rw [Real.dist_eq,abs_le] at hs
  rw [Allowed.automatic,Allowed.automatic,GainData.gain,GainData.gain,log_exp,log_exp,
    Real.dist_eq,abs_le]
  constructor <;> linarith only [hs.1,hs.2]

theorem gain_dist (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (b : P.menu.A) :
    dist (W.automatic d n b) (U.automatic d n b) ≤
      C.high * n * ((Report.buffer d n).card * δ) :=
  Speed.dist_of_log (C.pos.trans_le (C.range s W b).1) (C.pos.trans_le (C.range t U b).1)
    (C.range s W b).2 (C.range t U b).2 (C.log_gain_dist h b)

end Protocol.Certified
end UniqueCFT.Report
end
