module

public import UniqueCFT.Analysis.Rigidity.Profile.Truncate
public import UniqueCFT.Analysis.Rigidity.Profile.Integral

/-! Uniform comparison of the lattice sum and the integral after
cutting out all collisions and the remote tail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {χ ζ : Vector → ℝ} {r s : ℝ}

theorem Cutoff.windows (h : Cutoff χ r) (k : Cutoff ζ s) (ι : Type*)
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ B : ℕ → ℝ, ∀ (x : Config ι) (ε S R : ℝ), 0 < ε → ε ≤ S → s*S ≤ R →
      ‖x‖ ≤ R → (r+1)*ε ≤ (separation ι).val x →
      Window (separation (Option ι)) (extend x) (truncate χ ζ x ε S) B ε R := by
  obtain ⟨B,hB⟩ := h.truncate_bound k ι
  refine ⟨B,fun x ε S R he hs ht hx hv => ⟨continuous_extend _,
    fun i => ⟨(none,i),fun z t => extend_axis x z i t⟩,h.smooth_truncate k x ε S,
    fun p i z => hB p i x z ε S he hs,?_⟩⟩
  intro z hz
  have hu := (k.truncate_outer (he.trans_le hs) hz).trans ht
  have hf : exterior χ x ε z ≠ 0 := left_ne_zero_of_mul hz
  exact ⟨hu,Cutoff.extend_norm ((norm_nonneg x).trans hx) hx hu,h.exterior_dist he hv hf⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.truncate_integral (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n (x : Config ι) (ε S : ℝ),
      0 < ε → ε ≤ S → (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → s*S ≤ ((b:ℝ)^n)^A →
      ‖x‖ ≤ ((b:ℝ)^n)^A → (r+1)*ε ≤ (separation ι).val x →
      ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z : Grid (Fin 3),
          truncate χ ζ x ε S (site b n z) • kernel b C f (extend x (site b n z))) -
        ∫ z, truncate χ ζ x ε S z • kernel b C f (extend x z)‖ ≤ K / ((b:ℝ)^n)^p := by
  obtain ⟨B,hB⟩ := hχ.windows hζ ι
  obtain ⟨K,hK,hk⟩ := h.integral (separation_stable _) A d p hd B
  exact ⟨K,hK,fun n x ε S he hs hl ht hx hv =>
    hk n ε _ _ he hl (hB x ε S _ he hs ht hx hv)⟩

end UniqueCFT.Rigidity.Profile
end
