module

public import UniqueCFT.Lattice.Report.Fine
public import UniqueCFT.Lattice.Report.Protocol
import Mathlib.Tactic.Linarith

/-! Every active fine cell lies completely inside the next admissible
microscopic core. The required block ratio depends only on the compact
windows, not on the fine width, the previous slot, or the gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Mixing
open Response.Block (Index Table U weight entries site_close)
open Entropy (Pattern readPattern)
open Annulus (core)
open scoped Classical Topology

namespace Formula

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)

private theorem test_clearance (j : F.I) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Site, weight n (F.test j) i ≠ 0 →
      ‖latticePoint (n : ℝ)⁻¹ i‖ + 1 / (2*n : ℝ) ≤ r := by
  by_cases h : (tsupport ⇑(F.test j)).Nonempty
  · obtain ⟨x, hx, hmax⟩ := (F.interior j).1.isCompact.exists_isMaxOn h continuous_norm.continuousOn
    have hx' : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using (F.interior j).2 hx
    have ht : Tendsto (fun n : ℕ => (1:ℝ)/(2*n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
    filter_upwards [ht.eventually_le_const (sub_pos.mpr hx')] with n hn i hi
    exact (add_le_add (hmax (subset_tsupport _ hi)) hn).trans_eq (by ring)
  · exact .of_forall fun n i hi => (h ⟨latticePoint (n:ℝ)⁻¹ i, subset_tsupport _ hi⟩).elim

/-- The support statement is uniform over all fine widths. -/
def Fits (n : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ i ∈ F.active n, Seam.cell s i.val ⊆ core r ((s*n:ℕ):ℝ)⁻¹

theorem eventually_fits (hr : 0 < r) : ∀ᶠ n in atTop, F.Fits n := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr F.test_clearance]
    with n hn h s hs i hi x hx
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  have hc := h j i.val hj
  rw [Annulus.mem_core_iff (by positivity) hr]
  have ht := dist_triangle (latticePoint ((s*n:ℕ):ℝ)⁻¹ x) (latticePoint (n:ℝ)⁻¹ i.val) 0
  rw [dist_zero_right, dist_zero_right] at ht
  exact ht.trans ((add_le_add_left (site_close hs hn hx) _).trans (by rwa [add_comm]))

variable {F} {n s : ℕ}

theorem Fits.locality (hf : F.Fits n) (hs : 0 < s) (t : ℝ) (H : A → ℝ)
    {K : Site → Instrument A} (hk : ∀ i, (K i).sites ⊆ Seam.cell s i) (b : A) :
    SpinLocal (core r ((s*n:ℕ):ℝ)⁻¹) (fun σ => (F.effective n t H K σ).mass b) := by
  apply (Instrument.array_local (fun i : Index n => K i.val) (F.reads n t H b)).mono
  intro x hx
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
  exact hf s hs i hi (hk _ hx)

end Formula

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}

/-- All slots fit simultaneously for a single sufficiently large ratio. -/
theorem Protocol.eventually_fit (P : Protocol ν p) :
    ∀ᶠ n in atTop, ∀ i, (P.menu.rule i).Fits n :=
  eventually_all.mpr fun i => (P.menu.rule i).eventually_fits (P.radius_pos i)

namespace Allowed

variable (W : Allowed P s)

theorem copies_sites (i : Site) : (W.copies i).sites ⊆ Seam.cell s i := by
  have := W.pos
  exact Seam.core_subset_cell (by positivity) (inv_mul_cancel₀ (by positivity))
    (P.radius_pos W.slot) (P.radius_lt W.slot) i

theorem copies_flip (i : Site) (σ : SpinConfiguration) (b : P.menu.A) :
    ((W.copies i).kernel (fun x => !σ x)).mass (P.menu.flip b) =
      ((W.copies i).kernel σ).mass b :=
  W.flip (readPattern (P.domain s W.slot) (fun x => σ (x + s • i))) b

def output (n : ℕ) (i : P.menu.I) (t : ℝ) : SpinConfiguration → Law P.menu.A :=
  (P.menu.rule i).effective n t P.menu.mark W.copies

theorem output_lower (n : ℕ) (i : P.menu.I) (t : ℝ) (σ : SpinConfiguration) (b : P.menu.A) :
    P.menu.floor ≤ (W.output n i t σ).mass b :=
  (P.menu.rule i).effective_lower _ _ _ _ _ _

theorem output_flip (n : ℕ) (i : P.menu.I) (t : ℝ) (σ : SpinConfiguration) (b : P.menu.A) :
    (W.output n i t (fun x => !σ x)).mass (P.menu.flip b) = (W.output n i t σ).mass b :=
  (P.menu.rule i).effective_flip n t P.menu.mark P.menu.involutive P.menu.odd
    W.copies W.copies_flip σ b

theorem output_local {i : P.menu.I} (hf : (P.menu.rule i).Fits n) (t : ℝ)
    (σ τ : SpinConfiguration) (he : ∀ x ∈ P.domain (s*n) i, σ x = τ x) :
    W.output n i t σ = W.output n i t τ := by
  ext b
  exact hf.locality W.pos t P.menu.mark W.copies_sites b σ τ he

end Allowed
end UniqueCFT.Report
end
