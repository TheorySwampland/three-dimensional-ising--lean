module

public import StressTensor.Orbit.Cross
import UniqueCFT.Lattice.Even.WickLimit

/-! The squared displacement cost vanishes jointly as the mesh
and the physical slot displacements tend to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Separation
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {mesh : ℕ → ℝ} {μ η : FieldLaw} {K : CorrelationKernel}
    {z : ℝ → NormalizationFactor} {A : WightmanFamily 2} {Δ : ℝ}
    {R B δ : ℝ} {f : Point 2 → ℝ}
    {g h : Fin 4} {u v w y : ℕ → Shift}

def cost (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (u : Shift) : ℝ :=
  ∫ σ, (placed ν p P g h R f u σ - placed ν p P g h R f 0 σ) ^ 2 ∂ν.val.toMeasure

theorem displacement
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => cost ν p (P n) g h R f (u n)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℕ => (0 : Shift)) atTop (𝓝 0) := tendsto_const_nhds
  have h₁ := cross_difference hc hμ hK P hR hf hb hδ hg hu hu hu h0
  have h₂ := cross_difference hc hμ hK P hR hf hb hδ hg h0 h0 h0 hu
  have ha := h₁.add h₂
  rw [zero_add] at ha
  refine ha.congr fun n => ?_
  have hi := fun a b => integrable_placed_mul ν p (P n) g h R a b hf hb
  have hi₁ := (hi (u n) (u n)).sub (hi (u n) 0)
  have hi₂ := (hi 0 0).sub (hi 0 (u n))
  simp only [Pi.sub_def] at hi₁ hi₂
  unfold cost
  rw [← integral_add hi₁ hi₂]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

theorem joint_displacement
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖) :
    Tendsto (fun z : ℕ × Shift => cost ν p (P z.1) g h R f z.2)
      (atTop ×ˢ 𝓝 0) (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro z hz
  obtain ⟨hn,hu⟩ := tendsto_prod_iff'.mp hz
  let a := mesh ∘ Prod.fst ∘ z
  have ha : IsSubsequentialScalingLimit ν p a μ :=
    ⟨⟨fun _ => hμ.1.1 _,hμ.1.2.comp hn⟩,hμ.2.comp hn⟩
  exact displacement hc ha hK (fun n => P (z n).1) hR hf hb hδ hg hu

theorem uniform_displacement
    (hc : IsMagneticCFTLimit ν z η A Δ)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 0 < t → t < τ →
      ∀ᵐ e ∂configurationVolume 1 2, cost ν p (P n) g h R f (t • e) ≤ ε := by
  have hd := joint_displacement hc hμ hK P hR hf hb hδ hg
  obtain ⟨S,hS,T,hT,he⟩ := eventually_prod_iff.mp (hd.eventually_lt_const hε)
  obtain ⟨τ,hτ,ht⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hS] with n hn
  intro t hpos hsmall
  filter_upwards [ae_configuration 1 2] with e hb
  refine (he hn (show T (t • e) from ht ?_)).le
  rw [Metric.mem_ball, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  exact (mul_le_of_le_one_right hpos.le
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hb.2)).trans_lt hsmall

theorem placed_sq_bound
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      (∫ σ, (placed ν p (P n) g h R f 0 σ)^2 ∂ν.val.toMeasure) ≤ M := by
  have h0 : Tendsto (fun _ : ℕ => (0 : Shift)) atTop (𝓝 0) := tendsto_const_nhds
  obtain ⟨D,_,hd⟩ := cross_tail hμ hK P hR hb hδ hg h0 h0 1 one_pos
  refine ⟨(∫ _ : Config 2 2, D ∂configurationVolume R 2) + 1,?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨q,hq,_,hi,he⟩ := hn
  simp_rw [sq]
  rw [integral_placed_mul _ _ _ _ _ _ _ _ hf hb]
  refine (integral_mono_ae (integrable_crossDensity _ _ _ _ _ _ _ _ hf hb)
      ((integrable_const D).add hq) ?_).trans ?_
  · filter_upwards [he] with x hx
    exact (le_abs_self _).trans hx
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const D) hq]
  exact add_le_add le_rfl hi

end StressTensor.Orbit
end
