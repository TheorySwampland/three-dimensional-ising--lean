module

public import UniqueCFT.Entropy.Repair.CapParameter
public import UniqueCFT.Entropy.Repair.Loop
public import UniqueCFT.Geometry.LoopObservation

/-! Finite test bounds for the two end readings of the original cap.
The reflected lower coordinate and the upper coordinate are handled by
the same parameterized angular integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Geometry MeasureTheory Set Filter Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset Site → ℝ} {M : ℝ} {N R r β : Ω → ℝ}

def capSample (S : Finset Site → ℝ) (N R r : ℝ) (f : ℝ → ℝ) (ψ φ : ℝ) : ℝ :=
  sin φ * (N^2 * r * (rootMean S (N*r) - angular S (N*R + N*r) (N*r) ψ (f φ)))

theorem capSample_measurable (h : StripEntropy S M)
    (hn : Measurable N) (hR : Measurable R) (hr : Measurable r)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : (Ω × ℝ) × ℝ => capSample S (N p.1.1) (R p.1.1) (r p.1.1)
      f p.1.2 p.2) := by
  have h₁ : Measurable (fun z : (Ω × ℝ) × ℝ => N z.1.1) := hn.comp measurable_fst.fst
  have h₂ := (hn.mul hR).comp (show Measurable (fun z : (Ω × ℝ) × ℝ => z.1.1)
    from measurable_fst.fst)
  have h₃ := (hr).comp (show Measurable (fun z : (Ω × ℝ) × ℝ => z.1.1)
    from measurable_fst.fst)
  have h₄ := h₁.mul h₃
  have hd := angular_family S (h₂.add h₄) h₄ measurable_fst.snd (hf.comp measurable_snd)
  exact (measurable_sin.comp measurable_snd).mul (((h₁.pow_const (2 : ℕ)).mul h₃).mul
    (((rootMean_antitone h.submod h.site).measurable.comp h₄).sub hd))

theorem capSample_bound (hm : SiteBound S M) (N R r : ℝ) (f : ℝ → ℝ) (ψ φ : ℝ) :
    |capSample S N R r f ψ φ| ≤ |N^2*r| * (M+M) := by
  rw [capSample, abs_mul, abs_mul]
  apply (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_sin_le_one _)).trans
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (rootMean_abs_le hm _) (angular_bound hm _ _ _ _))) (abs_nonneg _)

theorem capAverage (h : StripEntropy S M) (hn : Observed μ N) (hR : Measurable R)
    (hr : Observed μ r) (hb : Observed μ β) {f : ℝ → ℝ} (hf : Measurable f) :
    Observed μ (fun x => angleAverage (fun ψ =>
      ∫ φ in Ioc 0 (β x / 2), capSample S (N x) (R x) (r x) f ψ φ)) := by
  apply Observed.angle
  apply (hb.half.left sectorLaw).window
  · exact capSample_measurable h hn.measurable hR hr.measurable hf
  obtain ⟨C,hc,hC⟩ := ((((hn.mul hn).mul hr).absolute.mul (Observed.const μ (M+M))).left
    sectorLaw).nonneg_bound
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with x hx φ
  apply (capSample_bound h.site _ _ _ _ _ _).trans
  rw [sq]
  exact (le_abs_self _).trans hx

end UniqueCFT.Entropy.Sweep.ArcLoop
end
