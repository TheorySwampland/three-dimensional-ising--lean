module

public import UniqueCFT.Conformal.Diamond.Scale
public import UniqueCFT.Conformal.Magnetic.LawOrdered
public import UniqueCFT.Conformal.Tube.RealBoundary
import UniqueCFT.Field.SimilarityDilation

/-! Dilation of real Wightman words fixes the holomorphic kernel of the
same reconstruction. Wick rotation on the ordered chamber then gives the
scaling law of the original random field, including overlapping tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    {Δ r : ℝ} {n : ℕ} {F : ComplexConfig 2 n → ℂ}

private theorem word_weight (h : ∀ s, (GNS.family R).Preserves (Diamond.scaleTest Δ s))
    (hr : 0 < r) {f : Fin n → RealTest} {u : Test 2 n}
    (hu : ∀ x, u x = ∏ i, (f i (x i) : ℂ)) :
    GNS.jointWeight Δ r n * R.W n (GNS.jointDilation n r hr u) = R.W n u := by
  let t := -Real.log r
  have ht : Real.exp (-t) = r := by simp [t, Real.exp_log hr]
  let v := GNS.jointWeight Δ r n • GNS.jointDilation n r hr u
  have hv (x : Config 2 n) : v x = ∏ i, (Diamond.scaleTest Δ t (f i) (x i) : ℂ) := by
    simp only [v, smul_apply, smul_eq_mul, GNS.jointDilation_apply, hu,
      Diamond.scaleTest_dilation, ht, Complex.ofReal_mul, Finset.prod_mul_distrib,
      Fin.prod_const, GNS.jointWeight, Complex.ofReal_inv, inv_pow, Complex.ofReal_pow]
    rfl
  have he := h t (List.ofFn f)
  change GNS.moment R.W ((List.ofFn f).map (Diamond.scaleTest Δ t)) =
    GNS.moment R.W (List.ofFn f) at he
  rw [List.map_ofFn, GNS.moment_ofFn R.W (Diamond.scaleTest Δ t ∘ f) v hv, GNS.moment_ofFn _ _ u hu] at he
  simpa only [v, (R.axioms.linear n).map_smul, smul_eq_mul] using he

theorem word_dilation_tube (h : ∀ s, (GNS.family R).Preserves (Diamond.scaleTest Δ s))
    (hr : 0 < r) (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : HasBoundaryValue F (R.W n)) :
    ∀ z ∈ forwardTube 2 n, F (r • z) = (r ^ (-(n : ℝ) * Δ) : ℝ) * F z := by
  have hF' := GNS.differentiableOn_scaleKernel (Δ := Δ) hr hF
  have hb' := GNS.boundary_scaleKernel (Δ := Δ) hr hb
  have hid : ∀ z ∈ forwardTube 2 n, (GNS.scaleKernel Δ r F - F) z = 0 := by
    apply Tube.zero_of_real_tensors (hF'.sub hF)
    intro f hf η hη
    let g (i : Fin n) : SchwartzMap (Point 2) ℂ :=
      SchwartzMap.postcompCLM Complex.ofRealCLM (f i)
    have hg (i) : HasCompactSupport (g i : Point 2 → ℂ) :=
      (hf i).comp_left (g := Complex.ofReal) Complex.ofReal_zero
    obtain ⟨u, hu, hc⟩ := IsingI.exists_compact_tensor g hg
    have hx : ∀ x, u x = ∏ i, (f i (x i) : ℂ) := hu
    have ht := (hb' u η hη).sub (hb u η hη)
    simp only [word_weight h hr hx, sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_sub (IsingI.integrable_approach_compact hF' hη hε hc)
      (IsingI.integrable_approach_compact hF hη hε hc)]
    simp only [Pi.sub_apply, sub_mul, hx]
  intro z hz
  have he := (sub_eq_zero.mp (hid _ (GNS.tube_smul hr hz))).symm
  rw [GNS.scaleKernel, inv_smul_smul₀ hr.ne', GNS.jointWeight, ← Complex.ofReal_inv,
    dilation_weight hr Δ n, Complex.ofReal_mul,
    mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr (pow_pos hr _).ne')] at he
  exact he

theorem scale_of_words (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : IsWightmanReconstruction μ R)
    (h : ∀ s, (GNS.family R).Preserves (Diamond.scaleTest Δ s)) :
    IsScaleCovariant μ Δ := by
  obtain ⟨_, E, he, hw, _⟩ := hR
  apply scale_of_time_ordered hμ hK
  intro n r hr x hx
  obtain ⟨F, hF, hb, hs⟩ := hw n
  have hwk := Tube.wick_eq_on_ordered he hK hF hs
  have hx' : r • x ∈ orderedPositiveTimeRegion 2 n := fun i =>
    ⟨mul_pos hr (hx i).1, fun j hij => mul_lt_mul_of_pos_left ((hx i).2 j hij) hr⟩
  have hm : wickRotate (r • x) = r • wickRotate x := (Tube.wickLinear n).map_smul r x
  apply Complex.ofReal_injective
  have hy : F (wickRotate (r • x)) = (K n (r • x) : ℂ) := hwk hx'
  have hz : F (wickRotate x) = (K n x : ℂ) := hwk hx
  rw [Complex.ofReal_mul, ← hy, ← hz, hm]
  exact word_dilation_tube h hr hF hb _ (IsingI.wickRotate_mem_forwardTube hx)

end UniqueCFT.Magnetic
end
