module

public import UniqueCFT.Entropy.Planar.SeparateWeight

/-!
# Symmetry of the density correction for separated updates

Each exterior is generated, modulo null sets, by the common exterior
and the opposite window. Test first on those rectangular events. The
two orders give the same integral by a product of ring predictions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m v v' n n' r r' e : MeasurableSpace α}
    [m₀ : MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g q q' : α → ℝ}

omit [IsFiniteMeasure μ] in
theorem JointEvents.intersection_eq (h : JointEvents μ n e v) (he : e ≤ m₀) (hv : v ≤ m₀)
    (hf : Integrable f μ) (hg : Integrable g μ) {s : Set α} (hs : MeasurableSet s)
    (hrect : ∀ A B, MeasurableSet[e] A → MeasurableSet[v] B →
      (∫ x in (A ∩ B) ∩ s, f x ∂μ) = ∫ x in (A ∩ B) ∩ s, g x ∂μ)
    {t : Set α} (ht : MeasurableSet[n] t) :
    (∫ x in t ∩ s, f x ∂μ) = ∫ x in t ∩ s, g x ∂μ := by
  rw [← setIntegral_indicator hs, ← setIntegral_indicator hs (f := g)]
  refine h.integral_eq he hv (hf.indicator hs) (hg.indicator hs) ?_ t ht
  intro A B hA hB
  rw [setIntegral_indicator hs, setIntegral_indicator hs]
  exact hrect A B hA hB

private theorem rectangle_integral (μ : Measure α) (f : α → ℝ) (A C : Set α)
    {B D : Set α} (hb : MeasurableSet B) (hd : MeasurableSet D) :
    (∫ x in (A ∩ B) ∩ (C ∩ D), f x ∂μ) =
      ∫ x in A ∩ C, (D.indicator (fun _ => (1 : ℝ)) * B.indicator (fun _ => (1 : ℝ)) * f) x ∂μ := by
  have he : (B ∩ D).indicator f =
      D.indicator (fun _ => (1 : ℝ)) * B.indicator (fun _ => (1 : ℝ)) * f := by
    funext x
    by_cases h₁ : x ∈ B <;> by_cases h₂ : x ∈ D <;> simp [h₁, h₂]
  rw [inter_inter_inter_comm, ← setIntegral_indicator (hb.inter hd), he]

variable [Fact (m ≤ m₀)]

theorem separate_ratio (c : Correction m n μ q) (d : Correction m n' μ q')
    (h : Reference μ v n r q) (h' : Reference μ v' n' r' q')
    (hj : JointEvents μ m n n') (ht : JointEvents μ n e v') (ht' : JointEvents μ n' e v)
    (hv : v ≤ n') (hv' : v' ≤ n) (hr : r ≤ e) (hr' : r' ≤ e)
    (he : e ≤ n) (he' : e ≤ n') :
    q * μ[q' | n] =ᵐ[μ] q' * μ[q | n'] := by
  have hm := (Fact.out : m ≤ m₀)
  have hn := c.sub.trans hm
  have hn' := d.sub.trans hm
  have hV := hv.trans hn'
  have hV' := hv'.trans hn
  have hE := he.trans hn
  have h₁ := c.record.mul ((d.record.cond n).mono c.sub)
  have h₂ := d.record.mul ((c.record.cond n').mono d.sub)
  apply hj.ae_eq hm hn hn' h₁ h₂
  intro s t hs ht₀
  refine ht.intersection_eq hE hV' (h₁.integrable hm) (h₂.integrable hm) (hn' _ ht₀) ?_ hs
  intro A B hA hB
  rw [inter_comm (A ∩ B) t]
  refine ht'.intersection_eq hE hV (h₁.integrable hm) (h₂.integrable hm)
    ((hE _ hA).inter (hV' _ hB)) ?_ ht₀
  intro C D hC hD
  rw [inter_comm (C ∩ D), rectangle_integral μ _ _ _ (hV' _ hB) (hV _ hD),
    rectangle_integral μ _ _ _ (hV' _ hB) (hV _ hD)]
  have hb := RecordBound.indicator_one (μ := μ) hB
  have hd := RecordBound.indicator_one (μ := μ) hD
  have hq := c.record.mono hm
  have hq' := d.record.mono hm
  rw [separate_weight h h' hq hq' hn hn' hv hv' hr he he' hd hb (hA.inter hC),
    mul_comm (D.indicator _) (B.indicator _),
    separate_weight h' h hq' hq hn' hn hv' hv hr' he' he hb hd (hA.inter hC),
    mul_comm (μ[_ | r]) (μ[_ | r'])]

end UniqueCFT.Entropy.Planar

end
