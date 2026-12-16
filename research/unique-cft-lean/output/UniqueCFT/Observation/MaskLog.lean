module

public import UniqueCFT.Observation.MaskDeformationLimit

/-! One global and one local model of each observation. Keeping the
log likelihoods before subtraction lets the screening condition be used
at a single sign, and the local deformation condition on a fixed input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Evaluation of a model log likelihood on the common masked input.
The parameters in each local model are expressed in its own chart. -/
structure MaskedLog (N M K : ℕ) (Ω : Type*) where
  full : Set Space → Point 2 → Ω → ℝ
  chart : Position → Set Space → Point 2 → Ω → ℝ

namespace MaskedLog

variable {N M K : ℕ} {Ω : Type*} (P : MaskedLog N M K Ω)

/-- No local model is needed at an already visible boundary cell. -/
def contrast (b : Point 2) : MaskedContrast N M K Ω where
  full E := P.full E b - P.full E (-b)
  localized p E := if p ∈ frozen N M K then 0 else exactContrast N p b (P.chart p E)
  corrected p E := if p ∈ frozen N M K then 0 else signedContrast N p b (P.chart p E)

theorem localized_eq (b : Point 2) {p : Position} (hp : p ∉ frozen N M K) :
    (P.contrast b).localized p = fun E => exactContrast N p b (P.chart p E) := by
  funext E
  simp only [contrast, ite_eq_right hp]

theorem corrected_eq (b : Point 2) {p : Position} (hp : p ∉ frozen N M K) :
    (P.contrast b).corrected p = fun E => signedContrast N p b (P.chart p E) := by
  funext E
  simp only [contrast, ite_eq_right hp]

/-- Single-sign discrepancy between the full and local changes, at a
fixed visible region. It precedes linearization of the local parameter. -/
def screeningError (b : Point 2) (p : ↥(grid N K)) (E : Set Space) : Ω → ℝ :=
  let A := (gridMask N M K).cell p
  MaskedContrast.change (fun G => P.full G b) A E -
    MaskedContrast.change (fun G => P.chart p G (gridParameter N p b)) A E

theorem screeningError_sub (b : Point 2) (p : ↥(grid N K)) (hp : p.val ∉ frozen N M K)
    (E : Set Space) :
    P.screeningError b p E - P.screeningError (-b) p E =
      MaskedContrast.change (P.contrast b).full ((gridMask N M K).cell p) E -
        MaskedContrast.change ((P.contrast b).localized p) ((gridMask N M K).cell p) E := by
  rw [P.localized_eq b hp]
  simp only [screeningError, MaskedContrast.change, contrast, exactContrast]
  abel

section Limit

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {l : Filter ι} {μ : ∀ i, Measure (X i)} {D : ∀ i, MaskedLog N M K (X i)}
    {s : Scale} {b : Point 2} {A C c₀ B : ℝ}

/-- The two deformation estimates are stated on deterministic inputs,
before the priority average, separately for each pair of parameters. -/
structure Deformation (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (X i))
    (D : ∀ i, MaskedLog N M K (X i)) (C c₀ : ℝ) : Prop where
  full : ∀ S, LimLogDeformation l μ (fun i => (D i).full ((gridMask N M K).region S))
    (C * s.N ^ 4 * s.L) (c₀ / s.L) (1 - s.δ)
  chart : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    LimLogDeformation l μ (fun i => (D i).chart p ((gridMask N M K).region S))
      (C * s.M ^ 5) (c₀ / s.M) (1 - s.δ)

/-- The single-sign screening condition on disjoint physical regions.
Only masks occurring in a revelation order are required. -/
def Screening (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (X i))
    (D : ∀ i, MaskedLog N M K (X i)) (b : Point 2) (B : ℝ) : Prop :=
  ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S : Finset ↥(grid N K),
    Disjoint ((gridMask N M K).cell p) ((gridMask N M K).region S) →
      LimAbsMoment l μ (fun i => (D i).screeningError b p ((gridMask N M K).region S))
        (B * s.M ^ (-(s.j : ℝ)))

/-- The outer-scale smallness condition also controls the original
parameter ball. -/
theorem parameter_mem_ball (hc : 2 * (s.h * s.L) ≤ c₀) (hb : sqLength b = s.h ^ 2) :
    radius b ≤ c₀ / s.L := by
  have he : radius b = s.h := (sq_eq_sq₀ (Real.sqrt_nonneg _) s.hh.le).mp
    ((radius_sq b).trans hb)
  rw [he, le_div_iff₀ s.L_pos]
  linarith [mul_pos s.hh s.L_pos]

/-- The simultaneous two-sign global log contrast satisfies the layered
bound at the initial boundary as well as at every other mask. -/
theorem Deformation.full_contrast (hd : Deformation s l μ D C c₀)
    (hc : 2 * (s.h * s.L) ≤ c₀) (hb : sqLength b = s.h ^ 2)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ 2 * A) (S : Finset ↥(grid N K)) :
    LimL2Bound l μ (fun i => ((D i).contrast b).full ((gridMask N M K).region S))
      (2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  refine (hd.full S b (-b) (parameter_mem_ball hc hb) (parameter_mem_ball hc hb')).mono ?_
  have hn := s.N_pos
  have hl := s.L_pos
  have hh := s.hh
  rw [sub_neg_eq_add, ← two_smul ℝ, radius_smul_of_sqLength (by norm_num) hh.le hb,
    Real.mul_rpow (by norm_num) hh.le]
  linarith only [mul_le_mul_of_nonneg_right hA
    (show 0 ≤ s.N ^ 4 * s.L * s.h ^ (1 - s.δ) by positivity)]

theorem Deformation.boundary (hd : Deformation s l μ D C c₀)
    (hc : 2 * (s.h * s.L) ≤ c₀) (hb : sqLength b = s.h ^ 2)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ 2 * A) :
    LimL2Bound l μ (fun i => ((D i).contrast b).full (gridMask N M K).boundary)
      (2 * A * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  simpa only [Mask.region_empty] using hd.full_contrast hc hb hA ∅

theorem Deformation.masked (hd : Deformation s l μ D C c₀)
    (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ A) (hb : sqLength b = s.h ^ 2)
    (p : ↥(grid N K)) (hp : p.val ∉ frozen N M K) (S : Finset ↥(grid N K)) :
    LimL2Bound l μ (fun i => ((D i).contrast b).corrected p ((gridMask N M K).region S))
      (A * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.h) ^ (1 - s.δ))) := by
  simp_rw [corrected_eq _ _ hp]
  exact lim_corrected_contrast hN hL hsmall hc hA hb p (hd.chart p hp S)

end Limit
end MaskedLog

end UniqueCFT.Observation.Tiling
end
