module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellUnit
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSum
import Mathlib.Tactic.Linarith

/-! The shell separator is tested on each small packet. In contrast
to pointwise bounds on speeds, the near-radial estimate recovers the
work of the forces at the actual positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Finset Circuit
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p : ℕ → E} {l b : ℕ → ℝ}
    {n m N : ℕ} {ε η δ : ℝ} {w : Fin (n+1) → ℝ} {u : Fin m → Fin (n+1) → ℝ}

private theorem vertex_le {v : E} {i : ℕ} (h : Near F ε (p i) v)
    (l : ℕ → ℝ) (hb : 0 ≤ b i) :
    -⟪force F p l b 0 i,p i⟫ - ε*(‖p i‖*‖force F p l b 0 i‖) ≤
    ⟪current F p l b 0 i,v⟫ := by
  have hf := (real_inner_le_norm (force F p l b 0 i) _).trans
    (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _))
  rw [inner_sub_right] at hf
  rw [current,Pi.zero_apply,zero_smul,add_zero,inner_sub_left,real_inner_smul_left,
    inner_gradient_left]
  linarith only [hf,mul_nonneg hb h.2]

theorem packet_charge (he : 0 ≤ ε) (hc : Calibrated F N ε (p 0))
    (hp : ∀ i ≤ n, ‖p i-p 0‖ ≤ ‖p 0‖/2) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 ≤ w i) (hs : size w ≤ N)
    (hJ : net (fun i : Fin (n+1) => current F p l b 0 i) w = 0) :
    let J := fun i : Fin (n+1) => current F p l b 0 i
    charge p J w (fun q => Real.log ‖chord p q‖ / Real.log ‖p 0‖) -
      (∑ i, w i * ⟪force F p l b 0 i,p i⟫) -
      ε*(∑ i, w i*(‖p i‖*‖force F p l b 0 i‖)) ≤
      ε * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  intro J
  let s := sites Fin.val w
  have ht (i : ℕ) (hi : i ∈ s) : ‖p i-p 0‖ ≤ ‖p 0‖/2 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact hp _ (Nat.le_of_lt_succ k.isLt)
  obtain ⟨V,hv,hg⟩ := hc.on_finset p s ((card_sites_le _ _).trans hs) ht
  have h₀ : -(∑ i, w i * ⟪force F p l b 0 i,p i⟫) -
      ε*(∑ i, w i*(‖p i‖*‖force F p l b 0 i‖)) ≤ ∑ i, ⟪w i • J i,V i⟫ := by
    rw [← sum_neg_distrib,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    have hm : (i:ℕ) ∈ s := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩,rfl⟩
    rw [real_inner_smul_left,mul_left_comm ε (w i),← mul_neg,← mul_sub]
    exact mul_le_mul_of_nonneg_left (vertex_le (hv i hm) l (hb i)) (hw i)
  rw [gap_sum (show net J w = 0 from hJ) V] at h₀
  let k := fun q => Real.log ‖chord p q‖ / Real.log ‖p 0‖
  have hd : ∀ q ∈ gaps s, ‖chord V q-k q • chord p q‖ ≤ ε*‖chord p q‖ := by
    intro q hq
    obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp hq).1
    exact hg _ ha _ hb'
  have hu := (gap_error (show net J w = 0 from hJ) p V k he hd).1
  unfold charge
  dsimp only [k,chord] at hu ⊢
  linarith only [h₀,hu]

theorem Charge.sum_le (h : Charge F δ η n p l b) (he : 0 ≤ ε)
    (hc : Calibrated F N ε (p 0)) (hp : ∀ i ≤ n, ‖p i-p 0‖ ≤ ‖p 0‖/2)
    (hu : ∀ j i, 0 ≤ u j i) (hs : ∀ i, ∑ j, u j i = 1)
    (hm : ∀ j, size (u j) ≤ N)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b 0 i) (u j) = 0) :
    let J := fun i : Fin (n+1) => current F p l b 0 i
    (∑ j, charge p J (u j) (fun q => Real.log ‖chord p q‖ / Real.log ‖p 0‖)) + 1 ≤
      ε*(defect F p l b 0 n +
        ∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) := by
  intro J
  have hh := sum_le_sum (s := univ) fun j _ =>
    packet_charge he hc hp h.test (hu j) (hm j) (hJ j)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    full_sum hs (fun i => ⟪force F p l b 0 i,p i⟫),
    full_sum hs (fun i => ‖p i‖*‖force F p l b 0 i‖)] at hh
  unfold defect
  dsimp only [J]
  linarith only [h.unit,hh]

end UniqueCFT.Rigidity.Velocity.Shell
end
