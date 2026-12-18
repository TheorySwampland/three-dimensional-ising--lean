module

public import StressTensor.Probe.Coarse.Curry
public import StressTensor.Probe.Coarse.Cover

/-! All positive coefficients and sublinear power cutoffs give one
scalar. A second family of fixed-ratio observations cannot change it. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter StressTensor.Affine
open scoped Topology

variable {X : ℝ → ℕ → ℝ → ℝ} {ω₀ ω η κ L L' : ℝ} {F : ℝ → ℝ}

theorem Fixed.exists_common (hf : Fixed X ω₀ F) (hw : 0 < ω₀) (hw' : ω₀ < 1)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ L : ℝ, Tendsto F (𝓝[>] 0) (𝓝 L) ∧ ∀ ω : ℝ, 0 < ω → ω < 1 →
      CoarseLimit X ω L ∧ ∀ c : ℝ, 0 < c →
        Tendsto (fun z : ℝ × ℝ => X z.2 (Unit.oddWidth (z.1*z.2)) (c * z.1^(-ω)))
          ((𝓝[>] 0).curry atTop) (𝓝 L) := by
  obtain ⟨v,hv,hl,_⟩ := hf.exists_limit hw hw' hx hη hκ
  exact ⟨v,hv,fun _ hω hu => ⟨change_exponent hl hw hx hη hκ hω hu,
    fun _ hc => curry_limit hl hw hx hη hκ hω hu hc⟩⟩

/-- Even when the two initial estimates use different
exponents, both can be measured at the same cutoff. -/
theorem unique (hl : CoarseLimit X ω₀ L) (hl' : CoarseLimit X ω L')
    (hw : 0 < ω₀) (hω : 0 < ω) (hx : WindowComparison X η κ)
    (hη : 0 < η) (hκ : 0 < κ) : L = L' := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have hu : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,_,hr,ht⟩ := regime hp hu hκ
  exact tendsto_nhds_unique
    (window_limit hr hx hη hκ ht (change_exponent hl hw hx hη hκ hp hu))
    (window_limit hr hx hη hκ ht (change_exponent hl' hω hx hη hκ hp hu))

theorem Fixed.tendsto_of_coarse (hf : Fixed X ω F) (hω : 0 < ω) (hu : ω < 1)
    (hl : CoarseLimit X ω₀ L) (hw : 0 < ω₀)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ) :
    Tendsto F (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨v,hv,hv',_⟩ := hf.exists_limit hω hu hx hη hκ
  rwa [unique hl hv' hw hω hx hη hκ]

end StressTensor.Probe.Coarse
end
