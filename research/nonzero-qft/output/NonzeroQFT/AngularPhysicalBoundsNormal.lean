module

public import NonzeroQFT.AngularMiddleLimit
public import NonzeroQFT.AngularPhysicalBoundsData
public import NonzeroQFT.AngularStripGlue

/-! The two-insertion cutoff limit near an arbitrary real angle and at either signed height. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Filter Set ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem abs_re_im_le_of_mem_closure_angularRectangle {a T : ℝ} {z : ℂ}
    (hT : 0 ≤ T) (hz : z ∈ closure (angularRectangle a T)) :
    |z.re| ≤ a ∧ |z.im| ≤ T := by
  apply (closure_minimal _ ((isClosed_le continuous_re.abs continuous_const).inter
    (isClosed_le continuous_im.abs continuous_const))) hz
  intro x hx
  exact ⟨abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩,
    abs_le.mpr ⟨(neg_nonpos.mpr hT).trans hx.2.1.le, hx.2.2.le⟩⟩

/-- On a recentered rectangle the first endpoint uses the reflected real center,
while the other endpoint and all three links use the original real center.
For either sign of the imaginary displacement, the regularized matrix elements
converge locally uniformly to the given strip function. Their limit at the
prescribed height obeys the quantitative two-insertion estimate. -/
theorem AngularOperatorWindow.signedCutoffLimit
    {a freq b q₀ c B M r u w₀ s : ℝ}
    {v w : ℂ → H} {Q : Fin 3 → ℂ → Op} {A : ℕ → Op}
    (hwin : AngularOperatorWindow v w Q A w₀ (b + 1) q₀ c B M)
    (ha : 0 < a) (hfreq : 0 < freq) (hfreqa : freq * a = Real.pi / 2)
    (hb : 0 < b) (hc : 0 < c) (hB : 0 < B) (hM : 1 ≤ M)
    (hs : |s| = 1) (hua : |u| + a ≤ w₀) (hwr : w₀ < r)
    {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S (angularVerticalStrip 0 r))
    (htrace : ∀ x : ℝ, |x| ≤ w₀ →
      Tendsto (fun j => angularInsertion v w (Q 0) (Q 1) (Q 2) (A j) x) atTop (𝓝 (S x))) :
    TendstoLocallyUniformlyOn
      (fun j z => angularInsertion v w (Q 0) (Q 1) (Q 2) (A j) ((u : ℂ) + (s : ℂ) * z))
      (fun z => S ((u : ℂ) + (s : ℂ) * z)) atTop (angularRectangle a (b + 1)) ∧
    Tendsto (fun j => angularInsertion v w (Q 0) (Q 1) (Q 2) (A j) ((u : ℂ) + (s : ℂ) * (b * I)))
      atTop (𝓝 (S ((u : ℂ) + (s : ℂ) * (b * I)))) ∧
    ‖S ((u : ℂ) + (s : ℂ) * (b * I))‖ ≤
      (6 * M ^ 2 * (angularCutoffRatio q₀ c * B)) *
        (1 + 20 * (1 + (freq * b - Real.log (1 - Real.exp (-(2 * freq)))))) := by
  let θ (z : ℂ) := (u : ℂ) + (s : ℂ) * z
  let θL (z : ℂ) := -(u : ℂ) + (s : ℂ) * z
  let V := v ∘ θL
  let W := w ∘ θ
  let P₁ := Q 0 ∘ θ
  let P₂ := Q 1 ∘ θ
  let P₃ := Q 2 ∘ θ
  have hθ : Differentiable ℂ θ := by unfold θ; fun_prop
  have hθL : Differentiable ℂ θL := by unfold θL; fun_prop
  have hθreal (x : ℝ) : θ x = ((u + s * x : ℝ) : ℂ) := by
    simp only [θ, Complex.ofReal_add, Complex.ofReal_mul]
  have hθref (z : ℂ) : θL (-conj z) = -conj (θ z) := by
    simp only [θ, θL, map_add, map_mul, conj_ofReal, mul_neg, neg_add]
  have hθLreal (x : ℝ) : θL (-(x : ℂ)) = -((u + s * x : ℝ) : ℂ) := by
    simpa only [conj_ofReal, hθreal] using hθref (x : ℂ)
  have heq (j : ℕ) (z : ℂ) :
      angularInsertion V W P₁ P₂ P₃ (A j) z =
        angularInsertion v w (Q 0) (Q 1) (Q 2) (A j) (θ z) := by
    simp only [angularInsertion, V, W, P₁, P₂, P₃, Function.comp_apply, hθref]
  have hT : 0 ≤ b + 1 := by positivity
  have hθwidth (z : ℂ) (hz : z ∈ closure (angularRectangle a (b + 1))) :
      |(θ z).re| ≤ w₀ := by
    have hre : (θ z).re = u + s * z.re := by
      simp only [θ, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    calc
      _ ≤ |u| + |s * z.re| := abs_add_le _ _
      _ = |u| + |z.re| := by rw [abs_mul, hs, one_mul]
      _ ≤ |u| + a := add_le_add_right (abs_re_im_le_of_mem_closure_angularRectangle hT hz).1 _
      _ ≤ w₀ := hua
  have hθheight (z : ℂ) (hz : z ∈ closure (angularRectangle a (b + 1))) :
      |(θ z).im| ≤ b + 1 := by
    have him : (θ z).im = s * z.im := by
      simp only [θ, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add]
    rw [him, abs_mul, hs, one_mul]
    exact (abs_re_im_le_of_mem_closure_angularRectangle hT hz).2
  have hmap : MapsTo θ (closure (angularRectangle a (b + 1))) (angularVerticalStrip 0 r) := by
    intro z hz
    simpa only [mem_angularVerticalStrip, sub_zero] using (hθwidth z hz).trans_lt hwr
  have hS' : DiffContOnCl ℂ (S ∘ θ) (angularRectangle a (b + 1)) :=
    (hS.comp hθ.differentiableOn hmap).diffContOnCl
  have hrealWidth (x : ℝ) (hx : (x : ℂ) ∈ frontier (angularRectangle a (b + 1))) :
      |u + s * x| ≤ w₀ := by
    simpa only [hθreal, Complex.ofReal_re] using hθwidth x (frontier_subset_closure hx)
  have htrace' (x : ℝ) (hx : (x : ℂ) ∈ frontier (angularRectangle a (b + 1))) :
      Tendsto (fun j => angularInsertion V W P₁ P₂ P₃ (A j) x) atTop (𝓝 ((S ∘ θ) x)) := by
    simpa only [heq, Function.comp_apply, hθreal] using htrace (u + s * x) (hrealWidth x hx)
  have hd' (z : ℂ) (hz : z ∈ closure (angularRectangle a (b + 1))) :
      DifferentiableAt ℂ V (-conj z) ∧ DifferentiableAt ℂ W z ∧
        DifferentiableAt ℂ P₁ z ∧ DifferentiableAt ℂ P₂ z ∧ DifferentiableAt ℂ P₃ z := by
    obtain ⟨hv, hw, hQ⟩ := hwin.differentiable (θ z) (hθwidth z hz) (hθheight z hz)
    have hV : DifferentiableAt ℂ v (θL (-conj z)) := hθref z ▸ hv
    exact ⟨hV.comp (-conj z) (hθL _), hw.comp z (hθ z),
      (hQ 0).comp z (hθ z), (hQ 1).comp z (hθ z), (hQ 2).comp z (hθ z)⟩
  obtain ⟨hlim, hnorm⟩ := angularInsertion_limit_of_real_trace ha hfreq hfreqa hb hc hB hM
    V W P₁ P₂ P₃ A hwin.selfAdjoint hwin.cutoffNorm hd'
    (fun z _ => ⟨hwin.contraction 0 (θ z), hwin.contraction 1 (θ z), hwin.contraction 2 (θ z)⟩)
    (fun z hz => by
      simpa only [V, W, Function.comp_apply, hθref] using hwin.endpointNorm (θ z) (hθwidth z hz))
    (fun j x hz => by
      simpa only [P₁, V, Function.comp_apply, hθreal, hθLreal] using
        (hwin.endpointTail j (u + s * x) (hrealWidth x hz)).1)
    (fun j x hz => by
      simpa only [P₃, W, Function.comp_apply, hθreal] using
        (hwin.endpointTail j (u + s * x) (hrealWidth x hz)).2)
    hS' htrace'
  have hz : (b : ℂ) * I ∈ angularRectangle a (b + 1) := by
    change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
    simpa [Complex.mul_re, Complex.mul_im] using And.intro
      (And.intro (neg_lt_zero.mpr ha) ha) (And.intro hb (by linarith : b < b + 1))
  have heqF : (fun j => angularInsertion V W P₁ P₂ P₃ (A j)) =
      fun j z => angularInsertion v w (Q 0) (Q 1) (Q 2) (A j) (θ z) :=
    funext fun j => funext (heq j)
  rw [heqF] at hlim
  exact ⟨hlim, hlim.tendsto_at hz, hnorm⟩

end NonzeroQFT
end
