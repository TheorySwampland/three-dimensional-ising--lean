module

public import UniqueCFT.Model.Report.Null.Remote
public import UniqueCFT.Conformal.Radial.ShellSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform decay against bounded field tests outside a dilating
sphere, including all layers of the original observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient localSpace outside base_summable shell_tail)
open scoped Classical RealInnerProductSpace

variable {μ : FieldLaw}

def RemoteDecay (u : Ambient μ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ k : ℕ in atTop, ∀ G : Ambient μ, G ∈ localSpace μ (outside (8*(k:ℝ))) →
      (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) → (1+(k:ℝ))^d * |⟪u,G⟫| ≤ M

theorem rapid_field_tail {x : ℕ → Ambient μ}
    (h : ∀ d : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^d * ‖x j‖)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d *
      ‖(∑' j, x j) - ∑ j ∈ Finset.range (k/40), x j‖ ≤ C := by
  let r (j : ℕ) := 41 * (1+(j:ℝ))
  have hr (j) : 1 ≤ r j := by unfold r; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hs : Summable (fun j : ℕ => r j^d * ‖x j‖) := by
    simpa only [r,mul_pow,mul_assoc] using (h d).mul_left (41^d)
  refine ⟨∑' j, r j^d * ‖x j‖,tsum_nonneg fun j =>
    mul_nonneg (pow_nonneg (zero_le_one.trans (hr j)) _) (norm_nonneg _),fun k => ?_⟩
  have he : (∑' j, x j) - ∑ j ∈ Finset.range (k/40), x j = ∑' j, x (j+k/40) :=
    sub_eq_of_eq_add' ((base_summable hr hs).sum_add_tsum_nat_add _).symm
  rw [he,←le_div_iff₀' (by positivity : 0 < (1+(k:ℝ))^d),div_eq_inv_mul]
  refine shell_tail (by positivity) hr hs ?_
  intro j hj
  have he : k ≤ (j+1)*40 := by omega
  have he' : (k:ℝ) ≤ ((j:ℝ)+1)*40 := by exact_mod_cast he
  unfold r
  linarith only [he',Nat.cast_nonneg (α := ℝ) j]

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A} {R : ℝ}
    {f : ℕ → (Site → P.menu.A) → ℝ} {b : ℕ → ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} {a : P.menu.A}

theorem invisible_remote (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    (hl : Lawful (table μ hL) Q a) (hf : ∀ j, Reads (box j) (f j))
    (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (hi : (fun x => ∑' j, f j x) ∈ invisible Q a) :
    RemoteDecay (∑' j, readField μ hL a (box j) (f j)) := by
  intro B hB d
  obtain ⟨M,hM,hm⟩ := remote_partial h hL hl hf hb hs hi hB d
  obtain ⟨C,hC,hc⟩ := rapid_field_tail (readField_summable μ hL a hb hs) d
  refine ⟨C*B+M,by positivity,?_⟩
  filter_upwards [hm] with k hk G hG hg
  have hn : ‖G‖ ≤ B := by
    have hh : ∀ᵐ X ∂μ.toMeasure, ‖G X‖ ≤ B := by simpa only [Real.norm_eq_abs] using hg
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB.le hh
  let u := ∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j)
  let v := ∑' j, readField μ hL a (box j) (f j)
  have hh : |⟪v,G⟫| ≤ ‖v-u‖ * ‖G‖ + |⟪u,G⟫| := by
    have hx := (abs_add_le ⟪v-u,G⟫ ⟪u,G⟫).trans
      (add_le_add (abs_real_inner_le_norm _ _) le_rfl)
    rwa [inner_sub_left,sub_add_cancel] at hx
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+(k:ℝ))^d)).trans ?_
  rw [mul_add,←mul_assoc]
  exact add_le_add (mul_le_mul (hc k) hn (norm_nonneg _) hC) (hk G hG hg)

end UniqueCFT.Report.Null
end
