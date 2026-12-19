module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
public import StressTensor.IsingIII.OPE.Buffered.Observation.Law
public import StressTensor.IsingIII.OPE.Buffered.Observation.Separation
public import StressTensor.IsingIII.Tilt.Boost.Euclidean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Transfer a local angular limit across a change of frame and a
finite linear combination of background labels. The radius of the
neighborhood is chosen before the angular law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
open scoped Topology

variable {Λ : Type*} {n m : ℕ} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {Δ C : ℝ}

private theorem integral_rotate (R : Point 2 → Point 2) (hR : Continuous R)
    (ω : Measure (Point 2)) (hu : ∀ᵐ u ∂ω, radius u = 1)
    (d : Fin m → ℂ) (P : Point 2 → ℂ) (Q : Fin m → Point 2 → ℂ)
    (he : ∀ u, radius u = 1 → P u = ∑ b, d b * Q b (R u))
    (hi : ∀ b, Integrable (Q b) (ω.map R)) :
    Integrable P ω ∧ (∫ u, P u ∂ω) = ∑ b, d b * ∫ u, Q b u ∂(ω.map R) := by
  have hc (b : Fin m) : Integrable (fun u => d b * Q b (R u)) ω :=
    ((hi b).comp_measurable hR.measurable).const_mul (d b)
  have hae : P =ᵐ[ω] fun u => ∑ b, d b * Q b (R u) := hu.mono he
  refine ⟨(integrable_finsetSum Finset.univ (fun b _ => hc b)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ (fun b _ => hc b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_map hR.measurable.aemeasurable (hi b).aestronglyMeasurable]

/-- The extra one covers the empty sum and vanishing coefficients. -/
private theorem combine_errors (d P A T : Fin m → ℂ) (q c : ℂ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ b, ‖(P b - A b) / q - c * T b‖ < ε / (1 + ∑ b, ‖d b‖)) :
    ‖((∑ b, d b * P b) - (∑ b, d b * A b)) / q - c * (∑ b, d b * T b)‖ < ε := by
  let S := ∑ b, ‖d b‖
  let δ := ε / (1 + S)
  have hS : 0 < 1 + S :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun b _ => norm_nonneg (d b))
  have hδ : 0 < δ := div_pos hε hS
  have he : ((∑ b, d b * P b) - (∑ b, d b * A b)) / q - c * (∑ b, d b * T b) =
      ∑ b, d b * ((P b - A b) / q - c * T b) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [he]
  calc
    _ ≤ ∑ b, ‖d b * ((P b - A b) / q - c * T b)‖ := norm_sum_le _ _
    _ ≤ ∑ b, ‖d b‖ * δ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h b).le (norm_nonneg _)
    _ = S * δ := (Finset.sum_mul _ _ _).symm
    _ < (1 + S) * δ := mul_lt_mul_of_pos_right (lt_add_of_pos_left _ one_pos) hδ
    _ = ε := mul_div_cancel₀ ε hS.ne'

private theorem transfer_scale {v : Circle} {t : ℝ} {k : Fin m → Fin n → Λ}
    {d : Fin m → ℂ} {l : Fin n → Λ} {x : Config 2 n} {p : Point 2} {r ε : ℝ}
    (hε : 0 < ε)
    (hpair : ∀ e, radius e = 1 → pair Δ K σ l x p e r =
      ∑ b, d b * pair Δ K σ (k b) (Tilt.rotate v t ∘ x) (Tilt.rotate v t p) (Tilt.rotate v t e) r)
    (hpol : ∀ e, polarized K τ l x p e =
      ∑ b, d b * polarized K τ (k b) (Tilt.rotate v t ∘ x) (Tilt.rotate v t p) (Tilt.rotate v t e))
    (hk : ∀ b, AtScale Δ C K σ τ (k b) (Tilt.rotate v t ∘ x) (Tilt.rotate v t p) r
      (ε / (1 + ∑ b, ‖d b‖))) :
    AtScale Δ C K σ τ l x p r ε := by
  intro e he ω hω hu hm
  let R := Tilt.rotate v t
  have hR : Continuous R := (Tilt.rotate_linear v t).continuous
  have hrad : ∀ u, radius (R u) = radius u := Tilt.rotate_radius v t
  have hω' : IsProbabilityMeasure (ω.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.measurable.aemeasurable).mpr hω
  have hu' : ∀ᵐ u ∂(ω.map R), radius u = 1 := by
    have hc : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
    have hs : MeasurableSet {u : Point 2 | radius u = 1} :=
      (isClosed_eq hc continuous_const).measurableSet
    exact (ae_map_iff hR.measurable.aemeasurable hs).mpr
      (hu.mono fun u hu₀ => (hrad u).trans hu₀)
  have hm' := map_moment R hR (Tilt.rotate_add_points v t) (Tilt.rotate_smul v t)
    hrad ω hω hu hm
  have hrot (b : Fin m) := hk b (R e) ((hrad e).trans he) (ω.map R) hω' hu' hm'
  let Q (b : Fin m) (u : Point 2) := pair Δ K σ (k b) (R ∘ x) (R p) u r
  obtain ⟨hi,havg⟩ := integral_rotate R hR ω hu d (fun u => pair Δ K σ l x p u r) Q
    hpair (fun b => (hrot b).1)
  refine ⟨hi, ?_⟩
  rw [hpair e he, havg, hpol]
  exact combine_errors d (fun b => Q b (R e)) (fun b => ∫ u, Q b u ∂(ω.map R))
    (fun b => polarized K τ (k b) (R ∘ x) (R p) (R e)) ((r : ℂ) ^ 3)
    ((-(3 * Δ) / (8 * Real.pi * C) : ℝ) : ℂ) hε (fun b => (hrot b).2)

/-- Pull the finitely many neighborhoods back through the same rotation.
The pointwise change of labels is only needed for separated insertions. -/
theorem transfer {v : Circle} {t : ℝ} {k : Fin m → Fin n → Λ} {d : Fin m → ℂ}
    {l : Fin n → Λ}
    (hpair : ∀ (x : Config 2 n) (p e : Point 2) (r : ℝ),
      Function.Injective (Fin.cons (p + (r / 2) • e) (Fin.cons (p - (r / 2) • e) x)) →
      pair Δ K σ l x p e r = ∑ b, d b * pair Δ K σ (k b)
        (Tilt.rotate v t ∘ x) (Tilt.rotate v t p) (Tilt.rotate v t e) r)
    (hpol : ∀ (x : Config 2 n) (p e : Point 2), Function.Injective (Fin.cons p x) →
      polarized K τ l x p e = ∑ b, d b * polarized K τ (k b)
        (Tilt.rotate v t ∘ x) (Tilt.rotate v t p) (Tilt.rotate v t e))
    {x : Config 2 n} {p : Point 2} (h : Function.Injective (Fin.cons p x))
    (hk : ∀ b, AtPoint Δ C K σ τ (k b) (Tilt.rotate v t ∘ x) (Tilt.rotate v t p)) :
    AtPoint Δ C K σ τ l x p := by
  intro ε hε
  let δ := ε / (1 + ∑ b, ‖d b‖)
  have hδ : 0 < δ :=
    div_pos hε (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun b _ => norm_nonneg (d b)))
  let R := Tilt.rotate v t
  let f : Point 2 × Config 2 n → Point 2 × Config 2 n := fun y => (R y.1, R ∘ y.2)
  have hR : Continuous R := (Tilt.rotate_linear v t).continuous
  have hf : Continuous f := by
    have h₁ : Continuous (fun y : Point 2 × Config 2 n => R y.1) := hR.comp continuous_fst
    have h₂ : Continuous (fun y : Point 2 × Config 2 n => R ∘ y.2) :=
      continuous_pi fun i => hR.comp ((continuous_apply i).comp continuous_snd)
    exact h₁.prodMk h₂
  have ht : Tendsto (Prod.map f (id : ℝ → ℝ)) (𝓝 (p,x) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (R p, R ∘ x) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (hf.tendsto (p,x)).prodMap tendsto_id
  have hrot : ∀ᶠ q in 𝓝 (R p, R ∘ x) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ b, AtScale Δ C K σ τ (k b) q.1.2 q.1.1 q.2 δ :=
    eventually_all.mpr fun b => hk b δ hδ
  filter_upwards [eventually_separated h, ht.eventually hrot] with q hq hq'
  exact transfer_scale (v := v) (t := t) (k := k) (d := d) (l := l)
    (x := q.1.2) (p := q.1.1) (r := q.2) hε
    (fun e he => hpair q.1.2 q.1.1 e q.2 (hq.2 e he))
    (fun e => hpol q.1.2 q.1.1 e hq.1) hq'

#check @transfer
#print axioms transfer

end StressTensor.IsingIII.OPE.Buffered.Observation
end
