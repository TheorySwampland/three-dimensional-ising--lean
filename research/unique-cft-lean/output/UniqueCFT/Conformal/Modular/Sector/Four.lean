module

public import UniqueCFT.Conformal.Modular.Sector.Transport
public import UniqueCFT.Geometry.Sector.Radius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Positivity

/-!
# The four angular sectors over a quadratic disk

A single good set of radii for each fixed quadruple suffices. The proof
first fills exceptional radii from below, then removes compact angular
support, then moves the resulting disk by a Lorentz transformation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector UniqueCFT.Modular.Inclusion Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {F A B C D : Profile} {b c t z r : ℝ}

/-- The normalized geometric input. The radius is R and the diameter is 2R. -/
def DiskLaw (G : Ground H) : Prop :=
  ∀ {A B C D : Profile}, Corners 1 1 0 A B C D →
    Trimmed 1 1 0 A → Trimmed 1 1 0 B → Trimmed 1 1 0 C → Trimmed 1 1 0 D →
    ∀ᵐ R : ℝ, 0 < R → ∀ {r : ℝ}, 0 < r →
      Identity G (2*R) ((2*R)⁻¹ • A) ((2*R)⁻¹ • B) ((2*R)⁻¹ • C) ((2*R)⁻¹ • D) r

theorem scaled_standard (G : Ground H) (hb : 0 < b) (h : Fits 1 1 0 F) :
    StandardAt (G.net.alg (sector (b⁻¹ • F) b)) G.vacuum := by
  have hf := h.rescaled (inv_pos.mpr hb)
  rw [mul_one] at hf
  simpa only [inv_inv] using standard_sector G (inv_pos.mpr hb) (inv_pos.mpr hb) hf

theorem scaled_limit (G : Ground H) (hb : 0 < b) (h : Fits 1 1 0 F) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Ioo 0 b) (hm : Monotone u) (hl : Tendsto u atTop (𝓝 b)) (hr : 0 < r) :
    StrongLimit (fun n => boostAt G.vacuum (G.net.alg (sector ((u n)⁻¹ • F) (u n))) r)
      atTop (boostAt G.vacuum (G.net.alg (sector (b⁻¹ • F) b)) r) := by
  have hF : 0 ≤ F := fun y => zero_le_one.trans (h.lower y)
  exact strong_exhaust G (scaled_standard G hb h)
    (fun n => scaled_standard G (hu n).1 h) (fun _ => isOpen_sector _ _)
    (fun n _ hnm => scaled_mono hF (hu n).1 (hm hnm)) (scaled_exhaust hF hb hu hl) hr

theorem DiskLaw.all_radius (core : DiskLaw G) (hb : 0 < b)
    (h : Corners 1 1 0 A B C D) (ha : Trimmed 1 1 0 A) (hB : Trimmed 1 1 0 B)
    (hc : Trimmed 1 1 0 C) (hd : Trimmed 1 1 0 D) (hr : 0 < r) :
    Identity G b (b⁻¹ • A) (b⁻¹ • B) (b⁻¹ • C) (b⁻¹ • D) r := by
  obtain ⟨u,hm,hu,hl⟩ := (Measure.dense_of_ae
    (core h ha hB hc hd)).exists_seq_strictMono_tendsto_of_lt (half_pos hb)
  have he : ∀ n, 2 * u n ∈ Ioo 0 b := fun n => ⟨mul_pos two_pos (hu n).1.1,
    (lt_div_iff₀' two_pos).mp (hu n).1.2⟩
  have hm' : Monotone (fun n => 2 * u n) :=
    fun _ _ huv => mul_le_mul_of_nonneg_left (hm.monotone huv) two_pos.le
  have hl' : Tendsto (fun n => 2 * u n) atTop (𝓝 b) := by
    simpa only [mul_div_cancel₀ b (two_ne_zero : (2:ℝ) ≠ 0)] using hl.const_mul 2
  exact (scaled_limit G hb h.fit11 he hm' hl' hr).four
    (scaled_limit G hb h.fit01 he hm' hl' hr) (scaled_limit G hb h.fit10 he hm' hl' hr)
    (scaled_limit G hb h.fit00 he hm' hl' hr)
    (Eventually.of_forall fun n => (hu n).2 (hu n).1.1 hr)

theorem DiskLaw.centered (core : DiskLaw G) (hc : 0 < c) (h : Corners c c 0 A B C D)
    (hr : 0 < r) : Identity G c⁻¹ A B C D r := by
  apply four_of_trimmed hc hc h hr
  intro P Q R S hh hp hq hR hs
  have hu (F : Profile) (hf : Trimmed c c 0 F) : Trimmed 1 1 0 (c⁻¹ • F) := by
    simpa only [inv_mul_cancel₀ hc.ne'] using hf.rescaled c⁻¹
  have hh' := hh.rescaled (inv_pos.mpr hc)
  rw [inv_mul_cancel₀ hc.ne'] at hh'
  simpa only [inv_inv,smul_smul,mul_inv_cancel₀ hc.ne',one_smul] using
    core.all_radius (inv_pos.mpr hc) hh' (hu _ hp) (hu _ hq) (hu _ hR) (hu _ hs) hr

theorem four (K : Kinematics G) (core : DiskLaw G) (hc : 0 < c) (ht : 0 < t)
    (h : Corners c t z A B C D) (hr : 0 < r) :
    Identity G t⁻¹ A B C D r :=
  of_centered K hc ht h hr fun hd hh => core.centered hd hh hr

end UniqueCFT.Modular.Sector
end
