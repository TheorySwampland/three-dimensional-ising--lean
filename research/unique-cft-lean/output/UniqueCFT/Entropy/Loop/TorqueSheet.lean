module

public import UniqueCFT.Entropy.Loop.TorqueRay
public import UniqueCFT.Entropy.Loop.TorqueEqual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper test for every terminal angle comes from the same panel.
Changing variables to the distance and the slope gives the distance
itself as the Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter TwoSided
open scoped Topology

namespace Panel

variable {S : Finset Site → ℝ} {A V E : Set ℂ} {t : ℂ → ℝ} {K L M : ℝ}

theorem Frame.measurable_pair (g : Frame K L A V E) (S : Finset Site → ℝ)
    (ht : Measurable t) : Measurable (pair S A V E t) :=
  (measurable_pressure_field S (window_history g.active (g.region.sdiff g.active) ht)
    (measurable_history g.active.measurable (g.region.sdiff g.active).measurable ht)).add
      (measurable_pressure_field S (window_history g.active (g.outer.sdiff g.region) ht.neg)
        (measurable_history g.active.measurable (g.outer.sdiff g.region).measurable ht.neg))

theorem pair_bound (hm : SiteBound S M) (A V E : Set ℂ) (t : ℂ → ℝ) (z : ℂ) :
    |pair S A V E t z| ≤ M + M := (abs_add_le _ _).trans
      (add_le_add (Repair.pressure_bound hm _ _) (Repair.pressure_bound hm _ _))

theorem Frame.pair_nonneg (g : Frame K L A V E) (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ht : Measurable t) (z : ℂ) : 0 ≤ pair S A V E t z := by
  let U := history A (V \ A) t z
  have hd : history A (E \ V) (-t) z ⊆ Uᶜ := by
    intro w hw h
    rcases hw with hw | ⟨hw,hw'⟩
    · exact hw.2 (h.elim And.left (fun h' => g.nested h'.1))
    rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff] at hw'
    exact h.elim (fun h' => h'.2 hw) (fun h' => h'.2.not_gt hw')
  have hu := (window_history g.active (g.region.sdiff g.active) ht z).measurable
  simpa only [sub_self] using g.inside_pair hs hm he ht hu hu ⟨Subset.rfl,hd⟩

end Panel

namespace Flux.Arm

variable (b : Arm) {L M : ℝ} {S : Finset Site → ℝ}

def test (S : Finset Site → ℝ) (L : ℝ) :=
  Panel.pair S (b.sector L) (b.chart.stage L) (b.chart.room L) b.time

def point (q s : ℝ) := b.tip s (s*q)

theorem point_u (q s : ℝ) : b.u (b.point q s) = s := b.tip_u _ _
theorem point_v (q s : ℝ) : b.v (b.point q s) = s*q := b.tip_v _ _

theorem measured_point : Measurable (Function.uncurry b.point) := by
  refine Complex.measurableEquivRealProd.symm.measurable.comp
    (show Measurable (fun p : ℝ × ℝ =>
      (b.base + b.slope*p.2 + p.2*p.1, b.sign*(p.2+b.start))) by fun_prop)

theorem point_mem {q s : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo 0 L) :
    b.point q s ∈ b.sector L := by
  change 0 < b.u _ ∧ b.u _ < L ∧ 0 < b.v _ ∧ b.v _ < b.u _
  simp only [b.point_u,b.point_v]
  exact ⟨hs.1,hs.2,mul_pos hs.1 hq.1,mul_lt_of_lt_one_right hs.1 hq.2⟩

theorem integrate_height (h : ℝ → ℝ) :
    (∫ s, h (b.sign*(s+b.start))) = ∫ y, h y := by
  rcases b.unit with h₁ | h₁
  · simp_rw [h₁,one_mul,integral_add_right_eq_self]
  simp_rw [h₁,neg_one_mul]
  exact (integral_add_right_eq_self (fun y => h (-y)) b.start).trans (integral_neg_eq_self h volume)

theorem line_integral (g : ℂ → ℝ) (s : ℝ) :
    (∫ x : ℝ, (b.sector L).indicator g (Complex.mk x (b.sign*(s+b.start)))) =
      (Ioo 0 L).indicator (fun u => ∫ q in Ioo (0:ℝ) 1, u*g (b.point q u)) s := by
  let y := b.sign*(s+b.start)
  let a := b.base+b.slope*s
  have mem (x : ℝ) : Complex.mk x y ∈ b.sector L ↔
      s ∈ Ioo 0 L ∧ x ∈ Ioo a (a+s) := by
    have hu : b.u (Complex.mk x y) = s := b.tip_u s 0
    change 0 < b.u _ ∧ b.u _ < L ∧ 0 < b.v _ ∧ b.v _ < b.u _ ↔ _
    rw [hu,v,hu]
    change 0 < s ∧ s < L ∧ 0 < x-b.base-b.slope*s ∧
      x-b.base-b.slope*s < s ↔ _
    simp only [a,mem_Ioo]
    grind
  by_cases hs : s ∈ Ioo 0 L
  · have he (x : ℝ) : (b.sector L).indicator g (Complex.mk x y) =
        (Ioo a (a+s)).indicator (fun x => g (Complex.mk x y)) x := by
      simp only [indicator,mem x,hs,true_and]
    rw [indicator_of_mem hs]
    unfold y at he
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le
        (le_add_of_nonneg_right hs.1.le),←intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,←smul_eq_mul]
    have hx := intervalIntegral.smul_integral_comp_add_mul
      (fun x : ℝ => g (Complex.mk x y)) (a := 0) (b := 1) s a
    rw [mul_zero,add_zero,mul_one] at hx
    exact hx.symm
  rw [indicator_of_notMem hs]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x =>
    indicator_of_notMem (mt ((mem x).mp · |>.1) hs) g)

theorem integral_panel {g : ℂ → ℝ} (hg : IntegrableOn g (b.sector L)) :
    (∫ z in b.sector L, g z) =
      ∫ s in Ioo 0 L, ∫ q in Ioo (0:ℝ) 1, s*g (b.point q s) := by
  let f := (b.sector L).indicator g ∘ Complex.measurableEquivRealProd.symm
  have ha : MeasurableSet (b.sector L) := (b.chart.sector_window L).measurable
  have hi : Integrable f (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr (hg.integrable_indicator ha)
  rw [←integral_indicator ha,←Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ p, f p ∂volume.prod volume) = _
  rw [integral_prod_symm f hi,←b.integrate_height,←integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (Eventually.of_forall (b.line_integral g))

end Flux.Arm
end UniqueCFT.Entropy.Sweep
end
