module

public import UniqueCFT.Lattice.Report.ReverseSourceBox
public import UniqueCFT.Lattice.Report.ReverseExteriorLimit
import Mathlib.Tactic.Ring

/-! Smoothing and bounded linearity of the reverse image of the fine
score. In particular, translating its center across one coarse block
only changes the common bound by the fixed block-dependent constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} {w : Weight} {C : ℝ}

namespace Allowed.Follows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def reverseMap (h : W.Follows V hn t) (a : P.menu.A) (x : Site → P.menu.A)
    (F : (Site → P.menu.A) → E →L[ℝ] ℝ) (hf : ∀ v, BoxBound w (C*‖v‖) (fun z => F z v)) :
    E →L[ℝ] ℝ := by
  let R := fun v => W.reverse hn t V.slot a (fun z => F z v) x
  have hi (v) := h.bound_limit a (hf v) x
  have ha (u v) : R (u+v) = R u + R v := by
    apply tendsto_nhds_unique (hi (u+v))
    refine ((hi u).add (hi v)).congr fun j => ?_
    simp only [Allowed.back,map_add,Law.mean_add]
  have hm (c : ℝ) (u : E) : R (c • u) = c • R u := by
    rw [smul_eq_mul]
    apply tendsto_nhds_unique (hi (c • u))
    refine ((hi u).const_mul c).congr fun j => ?_
    simp only [Allowed.back,map_smul,smul_eq_mul,Law.mean_const_mul]
  exact LinearMap.mkContinuous ⟨⟨R,ha⟩,hm⟩ C (fun v => h.reverse_bound a (hf v) x)

theorem reverseMap_apply (h : W.Follows V hn t) (a : P.menu.A) (x : Site → P.menu.A)
    (F : (Site → P.menu.A) → E →L[ℝ] ℝ) (hf : ∀ v, BoxBound w (C*‖v‖) (fun z => F z v))
    (v : E) :
    h.reverseMap a x F hf v = W.reverse hn t V.slot a (fun z => F z v) x := rfl

end Allowed.Follows

namespace Radial.Weight

theorem source_decay (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ C > (0:ℝ), ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {s : ℕ} {W : Allowed P s} {V : Allowed P (s*n)}
      {hn : 0 < n} {t : ℝ}, W.Follows V hn t → ∀ a b : P.menu.A,
      ∀ (h : Space P.menu.A) (i : Site), i ∈ box n →
        Projection.Decay (w.value⁻¹^3) (C*‖h‖) (W.reverse hn t V.slot b (source w a h i)) := by
  obtain ⟨C,hC,hs⟩ := w.reverse_smoothing hw
  filter_upwards [hs] with n he
  refine ⟨sourceCost w n * C,mul_pos (sourceCost_pos w n) hC,?_⟩
  intro ν p P s W V hn t h a b v i hi
  have hf := source_boxBound w a v i hi
  have hg := he h b hf.normalize
  have hd := hf.nonneg
  have hu : sourceCost w n * ‖v‖ * C = sourceCost w n * C * ‖v‖ := mul_right_comm _ _ _
  refine ⟨hg.pos,hg.lt,hu ▸ mul_nonneg hd hC.le,?_,?_⟩
  · intro x
    rw [h.reverse_scale b hf x,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left (hg.bound x) hd).trans_eq hu
  · intro m x y hxy
    rw [h.reverse_scale b hf x,h.reverse_scale b hf y,← mul_sub,abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left (hg.vary m x y hxy) hd).trans_eq
      (by rw [← mul_assoc,hu])

theorem cube_decay (w : Weight) : w.value^2 * (w.value⁻¹^3) < 1 := by
  have hp := w.pos
  rw [inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact pow_lt_pow_right₀ w.lo (by decide)

end Radial.Weight
end UniqueCFT.Report
end
