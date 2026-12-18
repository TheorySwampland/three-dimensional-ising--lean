module

public import StressTensor.Cone.Character
public import StressTensor.Cone.Source
public import StressTensor.Shear.Line
import StressTensor.Detect.Main
import StressTensor.ParityBridge.Localization

/-! Detection on the two open sides of the sphere gives a nonzero
positive vector and a nonzero dual vector. They need not come from the
same word. Strict pairing then puts the dual vector in the primal cone. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Shear
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.ParityBridge StressTensor.Separation
open scoped RealInnerProductSpace

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : E → Prop} {C : Set E} {x y : E}

theorem Cut.common (h : Cut P C) (hp : Strict P C)
    (hx : x ∈ C) (hn : x ≠ 0) (hy : P y) (hd : Dual C y) (hm : y ≠ 0) : y ∈ C := by
  obtain ⟨u,hu,v,hv,hv',ho,rfl⟩ := h.split hy
  rcases hp u hu v hv hv' ho with he|he
  · subst u
    rw [zero_sub] at hd hm
    have h0 := hd x hx
    rw [inner_neg_right,neg_nonneg] at h0
    have hz := (hp x hx v hv hv' (le_antisymm h0 (hv' x hx))).resolve_left hn
    exact False.elim (hm (by rw [hz,neg_zero]))
  · simpa only [he,sub_zero] using hu

end Algebra

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {r : Realization ν p b μ} {x : Space μ} {z : Ambient μ}

theorem component_pair (hx : Lowest hμ hcf x) (z : Ambient μ) :
    ⟪component hcf.1 3 (shell hcf.1 1 (complete hμ z)),x⟫ = ⟪z,x.val⟫ := by
  rw [component_inner,component_self _ hx.2,shell_pair _ hx.1]

private theorem component_nonzero (hx : Lowest hμ hcf x)
    {n : ℕ} {c : Fin n → Fin 4} {f : Fin n → RealTest}
    (he : z =ᵐ[μ.toMeasure] word c f)
    (hn : (∫ ω, x.val ω * word c f ω ∂μ.toMeasure) ≠ 0) :
    component hcf.1 3 (shell hcf.1 1 (complete hμ z)) ≠ 0 := by
  intro hz
  have hp := component_pair hx z
  rw [hz,inner_zero_left,real_inner_comm,← UniqueCFT.Signed.integral_product] at hp
  exact hn ((integral_congr_ae (he.symm.mono fun ω hω => congrArg (x.val ω * ·) hω)).trans hp.symm)

theorem primal_point (hx : Lowest hμ hcf x) (hn : x ≠ 0) (r : Realization ν p b μ)
    (hl : Exclusion hμ hcf.1) :
    ∃ z ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ), z ≠ 0 := by
  obtain ⟨n,c,f,hf,hi,_,hw⟩ := detect_inside hμ hn
  have hm := word_memLp hμ c f
  let z : Ambient μ := hm.toLp _
  have hz : z =ᵐ[μ.toMeasure] word c f := hm.coeFn_toLp
  have hlocal : z ∈ localSpace μ (inside 1) := by
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((word_local c hf ?_ hi).aestronglyMeasurable.congr hz.symm)
    intro g x h
    simpa only [inside,Set.mem_ofPred_eq,act_radius] using h
  have hp : Positive r Δ z := fun _ _ h => h.positive hf hz
  have hc := character_of_word hμ hz (parity_of_nonzero hx hw)
  exact ⟨_,(source hμ hcf r).projected hl (hp.shell hcf hlocal hc),component_nonzero hx hz hw⟩

theorem dual_point (hx : Lowest hμ hcf x) (hn : x ≠ 0) (r : Realization ν p b μ) :
    ∃ y, Lowest hμ hcf y ∧ Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y ∧ y ≠ 0 := by
  obtain ⟨n,c,f,hf,hi,_,hw⟩ := detect_outside hμ hn
  have hm := word_memLp hμ c f
  let z : Ambient μ := hm.toLp _
  have hz : z =ᵐ[μ.toMeasure] word c f := hm.coeFn_toLp
  have hlocal : z ∈ localSpace μ (outside 1) := by
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((word_local c hf ?_ hi).aestronglyMeasurable.congr hz.symm)
    intro g x h
    simpa only [outside,Set.mem_ofPred_eq,act_radius] using h
  have hc := character_of_word hμ hz (parity_of_nonzero hx hw)
  refine ⟨_,⟨(hc.complete.on_shell hcf.1 1).at_level hcf 3,component_mode hμ hcf _ _⟩,
    ?_,component_nonzero hx hz hw⟩
  intro u hu
  have hu' : Lowest hμ hcf u := hu.2
  rw [real_inner_comm,component_pair hu' z,real_inner_comm]
  have hv : ∀ v ∈ chamberCone hμ r Δ, 0 ≤ ⟪v.val,z⟫ :=
    fun _ hv => hv.2 z hlocal (Weighted.test r Δ hf hz)
  have hc' : IsClosed {v : Space μ | 0 ≤ ⟪v.val,z⟫} :=
    isClosed_le continuous_const (continuous_subtypeVal.inner continuous_const)
  exact closure_minimal (fun v hv' => hv v hv') hc' hu.1

theorem simple_of_strict (hl : Exclusion hμ hcf.1)
    (hp : Strict (Lowest hμ hcf) (sectionAtThree hμ hcf (chamberCone hμ r Δ))) :
    Simple hμ hcf.1 := by
  intro x y hx hx' hy hy' ho hn
  have he : Lowest hμ hcf x := ⟨hx,hx'⟩
  obtain ⟨u,hu,hu'⟩ := primal_point he hn r hl
  obtain ⟨v,hv,hd,hv'⟩ := dual_point he hn r
  have h := (source hμ hcf r).cut
  exact h.simple hp ⟨v,h.common hp hu hu' hv hd hv',hd,hv'⟩ he ⟨hy,hy'⟩ hn ho

end StressTensor.Cone
end
