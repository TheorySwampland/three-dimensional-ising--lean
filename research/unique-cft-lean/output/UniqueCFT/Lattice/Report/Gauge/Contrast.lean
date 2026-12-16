module

public import UniqueCFT.Lattice.Report.Gauge.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative sensitivity of a conditioned mean to replacement of one
letter. The cost is the local covariance bound times the size of the
projected change, independent of the total evidence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing
open scoped Classical

variable {ν : CriticalState} {X F G Q A B : Reading} {S T U : Finset Site}
    {m C δ M : ℝ}

def Contrast (ν : CriticalState) (X F : Reading) (T : Finset Site) (δ : ℝ) : Prop :=
  ∀ G : Reading, SpinLocal T G → (∀ σ, |G σ| ≤ 1) → |cov ν X F G| ≤ δ

theorem Contrast.scale (h : Contrast ν X F T δ) (hg : SpinLocal T G) (hc : 0 ≤ C)
    (hb : ∀ σ, |G σ| ≤ C) : |cov ν X F G| ≤ C * δ := by
  let q := fun σ => G σ / C
  have hq : SpinLocal T q := fun σ τ he => congrArg (· / C) (hg σ τ he)
  have hu (σ) : |q σ| ≤ 1 := by
    rcases hc.eq_or_lt with h₀|hp
    · simp [q,← h₀]
    · unfold q
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
      exact hb σ
  have he : G = fun σ => C * q σ := by
    funext σ
    rcases hc.eq_or_lt with h₀|hp
    · rw [← h₀,zero_mul]
      exact abs_nonpos_iff.mp ((hb σ).trans h₀.ge)
    · exact (mul_div_cancel₀ _ hp.ne').symm
  have ht : cov ν X F G = C * cov ν X F q := by
    have hs : (fun σ => C * q σ * F σ) = fun σ => C * (q σ * F σ) :=
      funext fun _ => mul_assoc _ _ _
    rw [he,cov_swap,cov_swap ν X F q,cov,cov,hs,mean_scale,mean_scale,mul_sub,mul_assoc]
  rw [ht,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h q hq hu) hc

theorem contrast_of_weights (hx : Positive S X) (hf : SpinLocal U F)
    (h : ∀ L, Positive T L →
      |weightedMean ν (fun σ => X σ * L σ) F - weightedMean ν X F| ≤ δ) :
    Contrast ν X F T (3*δ) := by
  intro G hg hb
  let L := fun σ => G σ + 2
  have hl : Positive T L := ⟨fun σ τ e => congrArg (·+2) (hg σ τ e),
    fun σ => by unfold L; linarith only [abs_le.mp (hb σ)]⟩
  have hm : 0 < weightedMean ν X L := div_pos ((hx.product hl).mass_pos ν) (hx.mass_pos ν)
  have hu := hx.mean_le ν hl.support (C := 3) fun σ => by
    unfold L; linarith only [abs_le.mp (hb σ)]
  have he : cov ν X F G = cov ν X L F := by
    have h₁ : weightedMean ν X G = weightedMean ν X L - 2 := by
      rw [← hx.mean_const ν 2,← mean_sub ν hx.support hl.support
        (T := T) (U := T) (fun _ _ _ => rfl)]
      exact congrArg _ (funext fun σ => (add_sub_cancel_right (G σ) 2).symm)
    have h₂ : weightedMean ν X (fun σ => G σ * F σ) =
        weightedMean ν X (fun σ => L σ * F σ) - 2 * weightedMean ν X F := by
      rw [← mean_scale,← mean_sub ν hx.support (hl.support.product hf)
        (U := U) (fun σ τ he => congrArg (2 * ·) (hf σ τ he))]
      exact congrArg _ (funext fun σ => by unfold L; ring)
    rw [cov_swap,cov,cov,h₁,h₂]
    ring
  rw [he,cov_factor ν hx hl,abs_mul,abs_of_pos hm]
  exact mul_le_mul hu (h L hl) (abs_nonneg _) (by norm_num)

theorem contrast_of_dual (hx : Positive S X) (hf : Positive U F) (hb : ∀ σ, F σ ≤ 1)
    (h : ∀ G, SpinLocal T G → (∀ σ, |G σ| ≤ 1) →
      |weightedMean ν (fun σ => X σ * F σ) G - weightedMean ν X G| ≤ δ) :
    Contrast ν X F T δ := by
  intro G hg hu
  rw [cov_factor ν hx hf,abs_mul,
    abs_of_pos (show 0 < weightedMean ν X F from
      div_pos ((hx.product hf).mass_pos ν) (hx.mass_pos ν))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hx.mean_le ν hf.support hb)).trans (h G hg hu)

end UniqueCFT.Report.Gauge
end
