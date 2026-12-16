module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellCap
public import UniqueCFT.Analysis.Rigidity.Velocity.ShellLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A local test with fixed slack and errors in units of the
cluster radius. The numerical tolerance depends only on dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Metric Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {δ : ℝ} {S : Set E}

def tolerance (d : ℕ) : ℝ := (8*(4*((d:ℝ)+1)*exp 2*d+3))⁻¹

theorem tolerance_pos (d : ℕ) : 0 < tolerance d := by unfold tolerance; positivity

private theorem balance (d : ℕ) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    1/8 + tolerance d*δ*(2*(2*((d:ℝ)+1)*exp 2/δ))*d + 3*(tolerance d*δ) ≤ 1/4 := by
  have ht := tolerance_pos d
  have hb : tolerance d*δ*(2*(2*((d:ℝ)+1)*exp 2/δ))*d =
      tolerance d*(4*((d:ℝ)+1)*exp 2*d) := by
    have hx := hδ.1
    field_simp
    ring
  have ha : tolerance d * (8*(4*((d:ℝ)+1)*exp 2*d+3)) = 1 := by
    exact inv_mul_cancel₀ (by positivity)
  rw [hb]
  linarith only [ha,mul_le_mul_of_nonneg_left hδ.2 ht.le]

theorem cluster_mild (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hp : ∀ t : ℝ, ∀ T ⊆ S ∩ zone t, (∀ x ∈ T, x ≠ 0) →
      (∀ x ∈ T, ∀ y ∈ T, ‖y-x‖ ≤ δ*‖x‖) →
        Local F (tolerance (Module.finrank ℝ E)*δ) (1/8) T) :
    Chain.MildSpeed S F 2 := by
  let d := Module.finrank ℝ E
  let B := 2*((d:ℝ)+1)*exp 2/δ
  let e := tolerance d*δ
  have hd := hδ.1
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := mul_pos (tolerance_pos d) hd
  have hm : 1/8 + e*(2*B)*d + 3*e ≤ 1/4 := balance d hδ
  have he' : 1+e ≤ 2 := by
    have ha : 0 ≤ e*(2*B)*d := by positivity
    linarith only [ha,hm]
  have ha : Chain.MildSpeed S F (1+e) := by
    refine cap_mild he.le (by norm_num : (0:ℝ) ≤ 1/8) hB hm ?_
    intro t T hT hn hx
    refine hp t T hT hn ?_
    intro x h₁ y h₂
    have hk : B*‖y-x‖ ≤ (d:ℝ)*(2*(exp 2 * ‖x‖)) := hx x h₁ y h₂
    refine (mul_le_mul_iff_right₀ hB).mp (hk.trans ?_)
    have hb : B*δ = 2*((d:ℝ)+1)*exp 2 := div_mul_cancel₀ _ hd.ne'
    rw [← mul_assoc B δ,hb]
    linarith only [mul_nonneg (exp_pos 2).le (norm_nonneg x)]
  intro n p h
  obtain ⟨V,hv,hg⟩ := ha n p h
  refine ⟨V,fun i hi => ?_,hg⟩
  exact ⟨(hv i hi).1.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _)),(hv i hi).2⟩

theorem ball_mild (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hp : ∀ x ∈ S, x ≠ 0 →
      Local F (tolerance (Module.finrank ℝ E)*δ) (1/8) (S ∩ closedBall x (δ*‖x‖))) :
    Chain.MildSpeed S F 2 := by
  refine cluster_mild hδ ?_
  intro t T ht hn hx n p h
  have h₀ := h 0 (Nat.zero_le _)
  have hT : T ⊆ S ∩ closedBall (p 0) (δ*‖p 0‖) :=
    fun y hy => ⟨(ht hy).1,mem_closedBall_iff_norm.mpr (hx _ h₀ y hy)⟩
  exact (hp _ (ht h₀).1 (hn _ h₀)).mono hT n p h

theorem cluster_failure (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ r > (0:ℝ), ∀ {S : Set E}, S ⊆ closedBall 0 r →
      ¬Chain.MildSpeed S F 2 →
      ∃ (n : ℕ) (p : ℕ → E),
        (∀ i ≤ n, p i ∈ S ∧ p i ≠ 0) ∧
        (∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ δ*‖p i‖) ∧
        (¬Path F (tolerance (Module.finrank ℝ E)*δ) (1/8) S n p) ∧
        ∀ q : Fin m → E, ∃ i ≤ n, p i ∉ Set.range q := by
  obtain ⟨r,hr,hs⟩ := sparse m hF hz hn
    (mul_pos (tolerance_pos (Module.finrank ℝ E)) hδ.1) (by norm_num : (0:ℝ) ≤ 1/8)
  refine ⟨r,hr,?_⟩
  intro S hS hf
  have hh := mt (cluster_mild (E := E) hδ (S := S) (F := F)) hf
  unfold Local at hh
  push Not at hh
  obtain ⟨t,T,ht,hx,hy,n,p,hp,hv⟩ := hh
  refine ⟨n,p,fun i hi => ⟨(ht (hp i hi)).1,hx _ (hp i hi)⟩,
    fun i hi j hj => hy _ (hp i hi) _ (hp j hj),fun h => hv (h.mono (fun _ h => (ht h).1)),?_⟩
  intro q
  by_contra! hq
  exact hv ((hs hS t n p (fun i hi => ht (hp i hi)) q hq).mono ht)

end UniqueCFT.Rigidity.Velocity.Shell
end
