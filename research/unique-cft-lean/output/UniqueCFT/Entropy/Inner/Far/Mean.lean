module

public import UniqueCFT.Entropy.Inner.Far.Four
public import UniqueCFT.Entropy.Inner.Far.Motion

/-! Integrate a signed disk entry over all positions and orientations
of the lattice. The inequality needs no derivative for the wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Polygon

variable {A C : ℂ → Set ℂ} {S : Finset Site → ℝ} {M : ℝ} {T P R : Set ℂ}

theorem Moving.four_measurable (hA : Moving A) (hC : Moving C) (S : Finset Site → ℝ) :
    Measurable (fun z => fourPrice S (A z) (C z) z) := by
  have h := (((hA.price_measurable S false).add (hC.price_measurable S false)).sub
    ((hA.inter hC).price_measurable S false)).sub ((hA.union hC).price_measurable S false)
  simpa only [Measurable,Pi.add_def,Pi.sub_def,price_false] using! h

theorem four_bound (h : SiteBound S M) (P R : Set ℂ) (z : ℂ) :
    |fourPrice S P R z| ≤ 4*M := by
  have hm (Q : Set ℂ) : |delta S Q z| ≤ M := by
    simpa only [price_false] using price_bound h (fun _ => Q) false z
  unfold fourPrice
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hm P) (hm R))) (hm _))) (hm _)).trans ?_)
  linarith

def meanGap (S : Finset Site → ℝ) (P R : Set ℂ) :=
  average S P + average S R - average S (P ∩ R) - average S (P ∪ R)

private theorem joint_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg

theorem Moving.four_mean (hA : Moving A) (hC : Moving C) (h : StripEntropy S M)
    (hP : Window P) (hR : Window R) (hT : Window T)
    (hs : ∀ᵐ ω ∂law, (∑ i ∈ sites ω T,
      entry S i (sites ω (A (position ω i))) (sites ω (C (position ω i)))) ≤
        gap S (sites ω P) (sites ω R)) :
    (∫ z in T, fourPrice S (A z) (C z) z) ≤ meanGap S P R := by
  have ep (z : ℂ) : fourPrice S (A z) (C z) z =
      price S A false z + price S C false z - price S (fun w => A w ∩ C w) false z -
        price S (fun w => A w ∪ C w) false z := by simp only [price_false,fourPrice]
  obtain ⟨ha,h₁,e₁⟩ := hA.integral h hT false
  obtain ⟨hc,h₂,e₂⟩ := hC.integral h hT false
  obtain ⟨hi,h₃,e₃⟩ := (hA.inter hC).integral h hT false
  obtain ⟨hu,h₄,e₄⟩ := (hA.union hC).integral h hT false
  have hp := integrable_sites S hP
  have hr := integrable_sites S hR
  have hi' := integrable_sites S (hP.inter hR)
  have hu' := integrable_sites S (hP.union hR)
  have he := integral_mono_ae (((ha.add hc).sub hi).sub hu) (((hp.add hr).sub hi').sub hu')
  simp only [Pi.add_def,Pi.sub_def] at he
  have hs' := he (by
    filter_upwards [hs] with ω hω
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,sampled,Bool.false_eq_true,
      ite_false,sites_inter hP.bounded hR.bounded,sites_union hP.bounded hR.bounded,
      sites_inter (hA.window _).bounded (hC.window _).bounded,
      sites_union (hA.window _).bounded (hC.window _).bounded]
    exact hω)
  rw [integral_sub ((joint_add ha hc).sub' hi) hu,integral_sub (joint_add ha hc) hi,integral_add ha hc,
    integral_sub ((joint_add hp hr).sub' hi') hu',integral_sub (joint_add hp hr) hi',integral_add hp hr,
    e₁,e₂,e₃,e₄] at hs'
  simp_rw [ep]
  rw [integral_sub ((joint_add h₁ h₂).sub' h₃) h₄,integral_sub (joint_add h₁ h₂) h₃,integral_add h₁ h₂]
  exact hs'

end UniqueCFT.Entropy.Sweep.Inner.Far
end
