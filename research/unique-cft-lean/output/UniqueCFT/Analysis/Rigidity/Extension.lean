module

public import UniqueCFT.Analysis.Rigidity.ExtensionScale
public import UniqueCFT.Analysis.Rigidity.ExtensionTable
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extending a strict derivative from the physical domain

Subtract the linear part. In compressed radial coordinates the
remaining function has Lipschitz constant two on a neighborhood
in the domain. Extend each table coordinate and undo the change of
variables by composition. The resulting function has the prescribed
strict derivative at the chosen point in the ambient space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter Metric Asymptotics
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℕ → Type*} [∀ n, Fintype (J n)]
    {D : Set E} {q : E} {T : E → lp (fun n => J n → ℝ) ∞}
    {A : E →L[ℝ] lp (fun n => J n → ℝ) ∞}

/-- Compression makes the residual Lipschitz in the new metric. -/
theorem Radii.residual {X : Type*} [MetricSpace X] {F : E → X} (d : Radii)
    (h : ∀ e : Ioi (0:ℝ), ∀ x ∈ D, ∀ y ∈ D,
      max (dist x q) (dist y q) < d.value e → dist (F x) (F y) ≤ e.val * dist x y)
    {x y : E} (hx : x ∈ D ∩ ball q (d.value ⟨1,one_pos⟩))
    (hy : y ∈ D ∩ ball q (d.value ⟨1,one_pos⟩)) :
    dist (F x) (F y) ≤ 2 * dist (d.compress q x) (d.compress q y) := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨1,one_pos⟩
  by_cases he : x = y
  · simp [he]
  have hd := dist_pos.mpr he
  refine le_trans ?_ (d.bounds q x y).1
  rw [← div_le_iff₀ hd]
  refine le_ciInf fun e => ?_
  rcases lt_or_ge (max (dist x q) (dist y q)) (d.value e) with h₀|h₀
  · exact ((div_le_iff₀ hd).mpr (h e x hx.1 y hy.1 h₀)).trans
      (le_add_of_nonneg_right
        (div_nonneg (le_max_of_le_left dist_nonneg) (d.pos e).le))
  have hu := h ⟨1,one_pos⟩ x hx.1 y hy.1 (max_lt hx.2 hy.2)
  exact ((div_le_iff₀ hd).mpr hu).trans (((one_le_div (d.pos e)).mpr h₀).trans
    (le_add_of_nonneg_left e.property.le))

omit [NormedSpace ℝ E] in
private theorem pullback {φ : E → E} (hq : q ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (T x) (T y) ≤ 2 * dist (φ x) (φ y)) :
    ∃ G : E → lp (fun n => J n → ℝ) ∞, LipschitzWith 2 G ∧ ∀ x ∈ D, G (φ x) = T x := by
  classical
  let f (y : E) := if hy : y ∈ φ '' D then T hy.choose else 0
  have he (x : E) (hx : x ∈ D) : f (φ x) = T x := by
    have hy : φ x ∈ φ '' D := mem_image_of_mem _ hx
    rw [show f (φ x) = T hy.choose from dite_eq_left hy]
    have hh := h _ hy.choose_spec.1 x hx
    rw [hy.choose_spec.2,dist_self,mul_zero] at hh
    exact dist_le_zero.mp hh
  have hl : LipschitzOnWith 2 f (φ '' D) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he _ hx,he _ hy]
    simpa only [NNReal.coe_ofNat] using h x hx y hy
  obtain ⟨G,hG,hg⟩ := extend_tables (mem_image_of_mem φ hq) hl
  exact ⟨G,hG,fun x hx => (hg (mem_image_of_mem φ hx)).symm.trans (he x hx)⟩

private theorem derivative (d : Radii) {G : E → lp (fun n => J n → ℝ) ∞}
    (hG : LipschitzWith 2 G) (q : E) (A : E →L[ℝ] lp (fun n => J n → ℝ) ∞) :
    HasStrictFDerivAt (fun x => G (d.compress q x) + A x) A q := by
  apply HasStrictFDerivAt.of_isLittleO
  refine isLittleO_iff.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hd⟩ := d.small (show 0 < ε/4 by positivity)
  filter_upwards [ball_mem_nhds (q,q) hδ] with z hz
  obtain ⟨x,y⟩ := z
  have hm := hd (max (dist x q) (dist y q)) (le_max_of_le_left dist_nonneg) hz
  have hl := lipschitzWith_iff_dist_le_mul.mp hG (d.compress q x) (d.compress q y)
  rw [NNReal.coe_ofNat] at hl
  have h := hl.trans (mul_le_mul_of_nonneg_left (d.bounds q x y).2 zero_le_two)
  have hv : dist (G (d.compress q x)) (G (d.compress q y)) ≤ ε * dist x y := by
    linarith only [h,mul_le_mul_of_nonneg_right hm (dist_nonneg (x := x) (y := y))]
  dsimp only
  rw [map_sub,add_sub_add_comm,add_sub_cancel_right,← dist_eq_norm,← dist_eq_norm]
  exact hv

theorem extend_strict (hq : q ∈ D)
    (h : HasFDerivAtFilter T A (𝓝[D] q ×ˢ 𝓝[D] q)) :
    ∃ U, HasStrictFDerivAt U A q ∧ ∀ᶠ x in 𝓝 q, x ∈ D → U x = T x := by
  let F (x : E) := T x - A x
  have estimate (e : Ioi (0:ℝ)) :
      ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, max (dist x q) (dist y q) < δ →
        dist (F x) (F y) ≤ e.val * dist x y := by
    have he := isLittleO_iff.mp h.isLittleO e.property
    rw [← nhdsWithin_prod_eq] at he
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp he
    refine ⟨δ,hδ,fun x hx y hy hm => ?_⟩
    have hv := hd (show (x,y) ∈ ball (q,q) δ ∩ (D ×ˢ D) from ⟨hm,hx,hy⟩)
    change ‖T x-T y-A (x-y)‖ ≤ e.val*‖x-y‖ at hv
    rw [dist_eq_norm,dist_eq_norm,show F x-F y = T x-T y-A (x-y) by unfold F; rw [map_sub]; abel]
    exact hv
  choose δ hδ hd using estimate
  let d : Radii := ⟨δ,hδ⟩
  have hm : q ∈ D ∩ ball q (δ ⟨1,one_pos⟩) := ⟨hq,mem_ball_self (hδ _)⟩
  obtain ⟨G,hG,he⟩ := pullback (T := F) (φ := d.compress q) hm
    (fun _ hx _ hy => d.residual hd hx hy)
  refine ⟨_,derivative d hG q A,?_⟩
  filter_upwards [ball_mem_nhds q (hδ ⟨1,one_pos⟩)] with x hx
  intro hv
  rw [he x ⟨hv,hx⟩]
  exact sub_add_cancel _ _

end UniqueCFT.Rigidity
end
