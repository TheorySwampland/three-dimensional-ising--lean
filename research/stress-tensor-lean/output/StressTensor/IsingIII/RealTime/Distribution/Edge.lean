module

public import StressTensor.IsingIII.RealTime.Distribution.Main
public import StressTensor.IsingIII.RealTime.Word.Mixed

/-! Identification of the mixed distribution on every separated
imaginary-time slice, followed by its joint real boundary. Both the
positions and the joint Schwartz test may move with the imaginary times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open MeasureTheory
open scoped ENNReal

section Translation

variable (P : Fin n → PointMatrix R) (a : Config 2 n)
    {z w : Fin n → Tube.PointC}

theorem product_translate (f : Fin n → 𝓢(Point 2, ℂ)) :
    (SchwartzMap.productTensor f).compSubConstCLM ℂ a =
      SchwartzMap.productTensor (fun i => (f i).compSubConstCLM ℂ (a i)) := by
  ext x
  simp only [SchwartzMap.compSubConstCLM_apply, SchwartzMap.productTensor_apply, Pi.sub_apply]

theorem distribution_translate (hP : ∀ i, (P i).Spatial)
    (hz : ∀ i, z i ∈ Tube.closed) (hw : ∀ i, w i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
      z i = Tube.realPoint (a ⟨i.val+1, hi⟩ - a i) + w i) :
    distribution P z hz =
      (distribution P w hw).comp (SchwartzMap.compSubConstCLM ℂ a) := by
  refine distribution_unique P z hz (fun f => ?_)
  rw [ContinuousLinearMap.comp_apply, product_translate, distribution_product]
  exact (translate_scalar P f a hP hz hw hg).symm

theorem distribution_real_after (hP : ∀ i, (P i).Spatial)
    {q : Tube.PointC} (hq : q ∈ Tube.closed) (F : Test 2 n) :
    distribution P (Tube.after q (fun j => Tube.realPoint (a j))) (Tube.after_real_closed hq a) F =
      realDistribution P (F.compSubConstCLM ℂ a) := by
  have hg (i : Fin n) (hi : i.val+1 < n) :
      Tube.after q (fun j => Tube.realPoint (a j)) i =
        Tube.realPoint (a ⟨i.val+1, hi⟩ - a i) + (0 : Fin n → Tube.PointC) i := by
    rw [Tube.after_real q a i hi, Pi.zero_apply, add_zero]
  rw [distribution_translate P a hP (Tube.after_real_closed hq a)
    (fun _ => Tube.closed_zero) hg]
  rfl

theorem distribution_vacuum (f : Fin n → 𝓢(Point 2, ℂ)) :
    realDistribution P (SchwartzMap.productTensor f) =
      ⟪GNS.vacuum R, product P f⟫_ℂ := by
  rw [realDistribution_product, scalar, vector_product]

theorem distribution_integral (hz : ∀ i, z i ∈ Tube.closed)
    (g : Config 2 n → ℂ) (hc : Continuous g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (he : ∀ f : Fin n → 𝓢(Point 2, ℂ), scalar P f z = ∫ x, weight f x * g x)
    (F : Test 2 n) :
    Integrable (fun x => F x * g x) ∧ pairing P F z = ∫ x, F x * g x := by
  constructor
  · refine ((F.integrable (μ := volume)).norm.mul_const B).mono'
      (F.continuous.mul hc).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hu : MemLp g ∞ volume :=
    memLp_top_of_bound hc.aestronglyMeasurable B (Eventually.of_forall hb)
  let W : Test 2 n →L[ℂ] ℂ :=
    (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) ℂ
      {s : Set (Test 2 n) | s.Finite}).symm (Lp.toTemperedDistribution (hu.toLp g))
  have hw (H : Test 2 n) : W H = ∫ x, H x * g x := by
    change Lp.toTemperedDistribution (hu.toLp g) H = _
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
  have hw' : distribution P z hz = W := by
    refine distribution_unique P z hz fun f => ?_
    rw [hw, he f]
    simp only [SchwartzMap.productTensor_apply, weight]
  rw [pairing_closed P F hz, hw', hw]

end Translation

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {mesh : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {ha : IsVanishingMesh mesh} (M : Unit.Model μ R p) (D : Source h p ha)
    {k m : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (F : Test 2 n) {a : Config 2 n} {s t : Fin n → ℝ} {v : ComplexConfig 2 n}

theorem mixed_distribution {q : Tube.PointC} (hq : q ∈ Tube.closed)
    (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) (hg : Kernel.Gaps a s t v) :
    Integrable (fun x => F x * Kernel.mixed D M i j e (displace v x)) ∧
    pairing (fun u => Pinch.matrix M D i j (e u)) F (Tube.after q v) =
      ∫ x, F x * Kernel.mixed D M i j e (displace v x) := by
  have hv := hg.ordered hs ht
  obtain ⟨B,_,hb⟩ := Kernel.mixed_local_bound D M i j e hv
  have hd : Continuous (displace v) := by
    unfold displace Tube.realPoint
    fun_prop
  exact distribution_integral (fun u => Pinch.matrix M D i j (e u))
    (gaps_after_closed hq hs ht hg) (fun x => Kernel.mixed D M i j e (displace v x))
    ((Kernel.differentiable_mixed D M i j e).continuousOn.comp_continuous hd
      (Kernel.ordered_displace hv)) (B := B) hb.self_of_nhds
    (fun f => (mixed_position M D i j e f hq hs ht hg).2) F

theorem lift_distribution (a : Config 2 n) {d : Fin n → ℝ} (hd : StrictMono d) :
    pairing (fun u => Pinch.matrix M D i j (e u)) F (Tube.after 0 (lift a d)) =
      ∫ x, F x * Kernel.mixed D M i j e (lift (a+x) d) := by
  obtain ⟨s,t,hs,ht,hg⟩ := lift_gaps a hd
  simpa only [displace_lift] using
    (mixed_distribution M D i j e F Tube.closed_zero hs ht hg).2

theorem mixed_distribution_boundary {ι : Type*} {l : Filter ι}
    {b : ι → Config 2 n} {d : ι → Fin n → ℝ} {g : ι → Test 2 n}
    (hb : Tendsto b l (𝓝 a)) (hd : Tendsto d l (𝓝 0))
    (hm : ∀ᶠ r in l, StrictMono (d r)) (hf : Tendsto g l (𝓝 F)) :
    Tendsto (fun r => ∫ x, g r x * Kernel.mixed D M i j e (lift (b r + x) (d r))) l
      (𝓝 (realDistribution (fun u => Pinch.matrix M D i j (e u)) (F.compSubConstCLM ℂ a))) := by
  let P := fun u => Pinch.matrix M D i j (e u)
  have hc : ∀ᶠ r in l, ∀ u, Tube.after 0 (lift (b r) (d r)) u ∈ Tube.closed := by
    filter_upwards [hm] with r hr
    obtain ⟨s,t,hs,ht,hg⟩ := lift_gaps (b r) hr
    exact gaps_after_closed Tube.closed_zero hs ht hg
  have hv := pairing_joint P (Tube.after_real_closed Tube.closed_zero a) hf
    (Tube.tendsto_after 0 (tendsto_lift hb hd)) hc
  rw [distribution_real_after P a (fun u => slot_spatial M D i j (e u)) Tube.closed_zero] at hv
  exact hv.congr' (hm.mono fun r hr => lift_distribution M D i j e (g r) (b r) hr)

end StressTensor.IsingIII.RealTime.Word
end
