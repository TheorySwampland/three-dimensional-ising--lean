module

public import UniqueCFT.Analysis.Rigidity.Profile.Descent
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform convergence of the normalized differences. The initial
bound is needed only on the chosen difference. This allows a separate
normalization of high pure derivatives on moving windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι J V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b p : ℕ} {t : Tower ι J b} {f : Table ι J V} {l : List ι}

def scaled (b : ℕ) (l : List ι) (n : ℕ) (g : Grid ι → V) (x : Grid ι) : V :=
  (((b:ℝ)^l.length)^n) • diff l g x

def Tower.sample (t : Tower ι J b) (l : List ι) (f : Table ι J V) (j : J) (n : ℕ) : V :=
  scaled b l n (f j n) (t.node j n)

variable [Fintype ι]

theorem jet_step (h₀ : Initial t (delta l f))
    (he : Decay t (rate b l.length) (defect b f))
    (hp : ∀ i, Decay t (rate b l.length) (delta (List.replicate p i) f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j n,
      dist (t.sample l f j n) (t.sample l f j (n+1)) ≤ C*(3/4)^n := by
  obtain ⟨K,hK,hu⟩ := cost (rate_nonneg _ _) he (higher h₀ he hp) 0
  let d := (b:ℝ)^l.length
  have hb : (0:ℝ) < b := by exact_mod_cast (by have := t.base; omega : 0 < b)
  have hd : 0 < d := pow_pos hb _
  have hh : d*rate b l.length = 3/4 := by
    change d*((3/4)*d⁻¹) = _
    rw [mul_left_comm,mul_inv_cancel₀ hd.ne',mul_one]
  refine ⟨d*K,by positivity,fun j n => ?_⟩
  let x := delta l f j n (t.node j n)
  let y := delta l f j (n+1) (t.node j (n+1))
  have hm : ‖y - d⁻¹ • x‖ ≤ K*(rate b l.length)^n :=
    hu j n _ _ (Band.refl _ _) ((t.nested j n).mono (Nat.sub_le b 1))
  rw [dist_comm,dist_eq_norm]
  change ‖d^(n+1) • y - d^n • x‖ ≤ d*K*(3/4)^n
  have hx : d^(n+1) • (d⁻¹ • x) = d^n • x := by
    rw [pow_succ,mul_smul,smul_inv_smul₀ hd.ne']
  rw [←hx,←smul_sub,norm_smul_of_nonneg (pow_nonneg hd.le _)]
  apply (mul_le_mul_of_nonneg_left hm (pow_nonneg hd.le (n+1))).trans_eq
  rw [←hh,mul_pow,pow_succ]
  ring

variable [CompleteSpace V]

theorem jet_limit (h₀ : Initial t (delta l f))
    (he : Decay t (rate b l.length) (defect b f))
    (hp : ∀ i, Decay t (rate b l.length) (delta (List.replicate p i) f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      let v := limUnder atTop (t.sample l f j)
      Tendsto (t.sample l f j) atTop (𝓝 v) ∧ ‖v‖ ≤ C ∧
        ∀ n, dist (t.sample l f j n) v ≤ C*(3/4)^n := by
  obtain ⟨K,hK,h₁⟩ := jet_step h₀ he hp
  obtain ⟨M,hM,h₂⟩ := h₀ 0
  have hr : (3/4:ℝ) < 1 := by norm_num
  refine ⟨M+K/(1-3/4),by have := sub_pos.mpr hr; positivity,fun j => ?_⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (h₁ j))
  dsimp only
  rw [hv.limUnder_eq]
  refine ⟨hv,?_,fun n => ?_⟩
  · have h₃ : ‖t.sample l f j 0‖ ≤ M := by
      simpa only [Tower.sample,scaled,delta,pow_zero,one_smul] using h₂ j _ (Band.refl _ _)
    have h₄ := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (h₁ j) hv
    rw [dist_comm,dist_eq_norm] at h₄
    linarith only [h₃,h₄,norm_le_norm_sub_add v (t.sample l f j 0)]
  apply (dist_le_of_le_geometric_of_tendsto _ _ hr (h₁ j) hv n).trans
  rw [add_mul,div_mul_eq_mul_div]
  exact le_add_of_nonneg_left (by positivity)

end UniqueCFT.Rigidity.Profile
end
