module

public import UniqueCFT.Conformal.Tube.Product

/-! Real compact tensor tests determine a holomorphic tube function.
Complexification is carried out one insertion at a time, so the input
Ward equation needs only real test functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ}
private abbrev CTest := SchwartzMap (Point 2) ℂ

private def part (φ : ℂ →L[ℝ] ℝ) (f : CTest) : CTest :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (SchwartzMap.postcompCLM φ f)

private theorem part_compact (φ : ℂ →L[ℝ] ℝ) {f : CTest}
    (hf : HasCompactSupport (f : Point 2 → ℂ)) :
    HasCompactSupport (part φ f : Point 2 → ℂ) :=
  hf.comp_left (g := fun z => (φ z : ℂ)) (by simp)

private def tensor (f : Fin n → CTest) (x : Config 2 n) := ∏ i, f i (x i)

private theorem tensor_split (f : Fin n → CTest) (i : Fin n) (x : Config 2 n) :
    tensor f x = tensor (Function.update f i (part Complex.reCLM (f i))) x +
      Complex.I * tensor (Function.update f i (part Complex.imCLM (f i))) x := by
  have he (g : CTest) : tensor (Function.update f i g) x =
      (∏ j ∈ Finset.univ.erase i, f j (x j)) * g (x i) := by
    unfold tensor
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [he, he, tensor, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change _ = _ * ((f i (x i)).re : ℂ) + Complex.I * (_ * ((f i (x i)).im : ℂ))
  rw [mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I, Complex.re_add_im]

private theorem integrable_tensor (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {f : Fin n → CTest} (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ))
    {η : Config 2 n} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => F (approach x η ε) * tensor f x) := by
  obtain ⟨u, hu, hc⟩ := IsingI.exists_compact_tensor f hf
  simpa only [hu, tensor] using IsingI.integrable_approach_compact hF hη hε hc

/-- Distributional uniqueness in the forward tube with only products of
real compact test functions in the boundary hypothesis. -/
theorem zero_of_real_tensors (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (h : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
      ∀ η : Config 2 n, ForwardDirection η →
        Tendsto (fun ε : ℝ => ∫ x, F (approach x η ε) * ∏ i, (f i (x i) : ℂ))
          (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ forwardTube 2 n, F z = 0 := by
  apply IsingI.eq_zero_of_boundary_prod_zero hF
  suffices hall : ∀ s : Finset (Fin n), ∀ f : Fin n → CTest,
      (∀ i, HasCompactSupport (f i : Point 2 → ℂ)) →
      (∀ i ∉ s, ∀ y, (f i y).im = 0) → ∀ η : Config 2 n, ForwardDirection η →
        Tendsto (fun ε : ℝ => ∫ x, F (approach x η ε) * tensor f x)
          (𝓝[>] 0) (𝓝 0) from
    fun f hf => hall Finset.univ f hf (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hr η hη
    let g (i : Fin n) : RealTest := SchwartzMap.postcompCLM Complex.reCLM (f i)
    have hg (i) : HasCompactSupport (g i : Point 2 → ℝ) :=
      (hf i).comp_left (g := Complex.re) rfl
    have he (i y) : (g i y : ℂ) = f i y := by
      change ((f i y).re : ℂ) = f i y
      exact Complex.ext rfl (hr i (by simp) y).symm
    simpa only [tensor, he] using h g hg η hη
  | @insert i s _ ih =>
    intro f hf hr η hη
    let g := fun φ => Function.update f i (part φ (f i))
    have hc (φ : ℂ →L[ℝ] ℝ) (j) : HasCompactSupport (g φ j : Point 2 → ℂ) := by
      by_cases hj : j = i
      · subst j
        rw [show g φ i = _ from Function.update_self _ _ _]
        exact part_compact φ (hf i)
      · rw [show g φ j = f j from Function.update_of_ne hj _ _]
        exact hf j
    have hp (φ : ℂ →L[ℝ] ℝ) : ∀ j ∉ s, ∀ y, (g φ j y).im = 0 := by
      intro j hj y
      by_cases he : j = i
      · subst j
        rw [show g φ i = _ from Function.update_self _ _ _]
        rfl
      · rw [show g φ j = f j from Function.update_of_ne he _ _]
        exact hr j (by simp [hj, he]) y
    have hl (φ) := ih (g φ) (hc φ) (hp φ) η hη
    have hlim := (hl Complex.reCLM).add ((hl Complex.imCLM).const_mul Complex.I)
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_const_mul, ← integral_add (integrable_tensor hF (hc _) hη hε)
      ((integrable_tensor hF (hc _) hη hε).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    rw [tensor_split f i x]
    unfold g
    ring

end UniqueCFT.Tube
end
