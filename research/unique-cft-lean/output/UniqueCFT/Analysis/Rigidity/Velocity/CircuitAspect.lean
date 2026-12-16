module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitResidualBound
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reference log radii incur a fee bounded by the transport across
the same cuts. A common reference suffices on packets of bounded
aspect ratio, including packets with zero-length chords. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ}
    {h : ℕ → ℝ} {K r R : ℝ}

theorem gaps_size (z : ι → ℕ) (u : ι → ℝ) : (gaps (sites z u)).card ≤ size u := by
  have hi : Set.InjOn Prod.fst (gaps (sites z u) : Set (ℕ × ℕ)) := by
    intro q hq t ht he
    exact gap_unique hq ht (mem_Ico.mpr ⟨le_rfl,(mem_filter.mp hq).2.1⟩)
      (by rw [he]; exact mem_Ico.mpr ⟨le_rfl,(mem_filter.mp ht).2.1⟩)
  rw [← card_image_of_injOn hi]
  refine le_trans (card_le_card (t := sites z u) ?_) card_image_le
  exact image_subset_iff.mpr fun q hq => (mem_product.mp (mem_filter.mp hq).1).1

theorem log_price_bound (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hK : 0 ≤ K)
    (hb : ∀ q ∈ gaps (sites Fin.val w), 0 < ‖chord p q‖ →
      ∀ k, k = q.1 ∨ k = q.2 → |log ‖chord p q‖ - h k| ≤ K) :
    logPrice p J w α h ≤ (2 * size w * K) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  let T := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
  let G := gaps (sites Fin.val w)
  have hT : 0 ≤ T := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc (k : ℕ) : |residual p Fin.val J w α k| ≤ T :=
    abs_residual_le (p := p) (z := Fin.val) (fun i => Nat.le_of_lt_succ i.isLt) hw ha hJ hm k
  calc
    _ ≤ ∑ _q ∈ G, (T*K+T*K) := by
      refine sum_le_sum fun q hq => ?_
      unfold logFee
      split
      · exact add_nonneg (mul_nonneg hT hK) (mul_nonneg hT hK)
      next he =>
        have hq' := hb q hq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))
        exact add_le_add (mul_le_mul (hc _) (hq' _ (.inl rfl)) (abs_nonneg _) hT)
          (mul_le_mul (hc _) (hq' _ (.inr rfl)) (abs_nonneg _) hT)
    _ = (G.card:ℝ) * (T*K+T*K) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (size w:ℝ) * (T*K+T*K) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (gaps_size _ _)) (add_nonneg (mul_nonneg hT hK) (mul_nonneg hT hK))
    _ = _ := by change _ = _*T; ring

theorem log_price_aspect (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hr : 0 < r) (hrR : r ≤ R)
    (hb : ∀ q ∈ gaps (sites Fin.val w), 0 < ‖chord p q‖ →
      r ≤ ‖chord p q‖ ∧ ‖chord p q‖ ≤ R) :
    ∃ h, Consistent p w h ∧ logPrice p J w α h ≤
      (size w * (log R - log r)) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  let h := fun _ : ℕ => (log R + log r) / 2
  refine ⟨h,fun _ _ _ => rfl,?_⟩
  have ht : 0 ≤ (log R - log r)/2 :=
    div_nonneg (sub_nonneg.mpr (log_le_log hr hrR)) (by norm_num)
  rw [show (size w:ℝ) * (log R-log r) = 2 * size w * ((log R-log r)/2) by ring]
  refine log_price_bound hw ha hJ hm ht ?_
  intro q hq hp _ _
  obtain ⟨h₁,h₂⟩ := hb q hq hp
  unfold h
  rw [abs_le]
  constructor <;> linarith only [log_le_log hr h₁,log_le_log hp h₂]

end UniqueCFT.Rigidity.Velocity.Circuit
end
