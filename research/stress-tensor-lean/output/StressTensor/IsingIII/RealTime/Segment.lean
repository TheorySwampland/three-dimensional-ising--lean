module

public import StressTensor.IsingIII.RealTime.Transfer
import Mathlib.Tactic.Linarith

/-! Operators between two signed Euclidean slices. Shortening either
end of a segment amounts to applying the original time heat semigroup
on that side. No boundedness is required of either endpoint vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki Wick.Locality
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

theorem opNorm_of_matrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x y, ‖⟪x, A y⟫_ℂ‖ ≤ ‖x‖ * (B * ‖y‖)) : ‖A‖ ≤ B := by
  apply A.opNorm_le_bound hb
  intro y
  by_cases hz : A y = 0
  · rw [hz, norm_zero]
    positivity
  have hh := h (A y) y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hz)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {f g : Radial.Ambient (Probe.law μ p)} {l r s : ℝ}

theorem receive_left (hl : l ≤ s) (x : GNS.space R) :
    M.receiveIso hμ l x ∈ record (Probe.law μ p) (below s) :=
  record_mono (U := below l) (fun _ hq => lt_of_lt_of_le hq hl) (receive_below M hμ _ _)

theorem receive_right (hr : s ≤ r) (x : GNS.space R) :
    M.receiveIso hμ r x ∈ record (Probe.law μ p) (above s) :=
  record_mono (U := above r) (fun _ hq => lt_of_le_of_lt hr hq) (receive_above M hμ _ _)

theorem compress_left (hl : l ≤ s) (x : GNS.space R) :
    (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (Wick.sampleShift hμ (-s) (M.receiveIso hμ l x)) =
      M.identification hμ ((timeHeat R).T (s-l) x) := by
  rw [shift_receive, show -s+l = -(s-l) by ring]
  exact project_receive_neg M hμ (sub_nonneg.mpr hl) x

theorem compress_right (hr : s ≤ r) (x : GNS.space R) :
    (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (Wick.sampleShift hμ (-s) (M.receiveIso hμ r x)) =
      M.identification hμ ((timeHeat R).T (r-s) x) := by
  rw [shift_receive, show -s+r = r-s by ring]
  exact (M.project hμ (sub_nonneg.mpr hr) x).symm

theorem shorten_left (hl : l ≤ s) {Y : Bulk (Probe.law μ p)}
    (hy : Y ∈ record (Probe.law μ p) (above s)) (x : GNS.space R) :
    ⟪M.receiveIso hμ l x, Y⟫_ℂ =
      ⟪M.receiveIso hμ s ((timeHeat R).T (s-l) x), Y⟫_ℂ := by
  rw [separate_at hμ (receive_left M hμ hl x) hy,
    separate_at hμ (receive_below M hμ s _) hy, compress_left M hμ hl,
    compress_left M hμ le_rfl, sub_self, (timeHeat R).zero]

theorem shorten_right (hr : s ≤ r) {X : Bulk (Probe.law μ p)}
    (hx : X ∈ record (Probe.law μ p) (below s)) (y : GNS.space R) :
    ⟪X, M.receiveIso hμ r y⟫_ℂ =
      ⟪X, M.receiveIso hμ s ((timeHeat R).T (r-s) y)⟫_ℂ := by
  rw [separate_at hμ hx (receive_right M hμ hr y),
    separate_at hμ hx (receive_above M hμ s _), compress_right M hμ hr,
    compress_right M hμ le_rfl, sub_self, (timeHeat R).zero]

def segment (hf : Joint.Capped (μ := Probe.law μ p) f) (l r : ℝ) :
    GNS.space R →L[ℂ] GNS.space R :=
  (ContinuousLinearMap.adjoint (M.receiveIso hμ l).toContinuousLinearMap).comp
    ((multiplier hf).comp (M.receiveIso hμ r).toContinuousLinearMap)

theorem segment_inner (hf : Joint.Capped (μ := Probe.law μ p) f)
    (l r : ℝ) (x y : GNS.space R) :
    ⟪x, segment M hμ hf l r y⟫_ℂ =
      ⟪M.receiveIso hμ l x, multiplier hf (M.receiveIso hμ r y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem segment_integral (hf : Joint.Capped (μ := Probe.law μ p) f)
    (l r : ℝ) (x y : GNS.space R) :
    ⟪x, segment M hμ hf l r y⟫_ℂ =
      ∫ ω, conj (M.receiveIso hμ l x ω) * (f ω : ℂ) * M.receiveIso hμ r y ω
        ∂(Probe.law μ p).toMeasure := by
  rw [segment_inner, multiplier_inner]

theorem segment_norm (hf : Joint.Capped (μ := Probe.law μ p) f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ ω ∂(Probe.law μ p).toMeasure, |f ω| ≤ B) (l r : ℝ) :
    ‖segment M hμ hf l r‖ ≤ B := by
  apply opNorm_of_matrix hB
  intro x y
  rw [segment_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map, ← (M.receiveIso hμ r).norm_map y]
  exact mul_le_mul_of_nonneg_left (multiplier_norm hf hb _) (norm_nonneg _)

theorem segment_left (hf : Joint.Capped (μ := Probe.law μ p) f)
    (hl : l ≤ s) (hr : s ≤ r) (h : f ∈ Radial.localSpace (Probe.law μ p) (above s))
    (x y : GNS.space R) :
    ⟪x, segment M hμ hf l r y⟫_ℂ =
      ⟪(timeHeat R).T (s-l) x, segment M hμ hf s r y⟫_ℂ := by
  rw [segment_inner, segment_inner]
  exact shorten_left M hμ hl (multiplier_local hf h (receive_right M hμ hr y)) x

theorem segment_right (hf : Joint.Capped (μ := Probe.law μ p) f)
    (hl : l ≤ s) (hr : s ≤ r) (h : f ∈ Radial.localSpace (Probe.law μ p) (below s))
    (x y : GNS.space R) :
    ⟪x, segment M hμ hf l r y⟫_ℂ =
      ⟪x, segment M hμ hf l s ((timeHeat R).T (r-s) y)⟫_ℂ := by
  rw [segment_inner, segment_inner, ← multiplier_symmetric, ← multiplier_symmetric]
  exact shorten_right M hμ hr (multiplier_local hf h (receive_left M hμ hl x)) y

theorem segment_reflect (hf : Joint.Capped (μ := Probe.law μ p) f) {c : ℝ}
    (he : Wick.reflectLp hμ f = c • f) (l r : ℝ) (x y : GNS.space R) :
    ⟪x, segment M hμ hf l r y⟫_ℂ =
      (c : ℂ) * conj ⟪y, segment M hμ hf (-r) (-l) x⟫_ℂ := by
  have hh (z : Bulk (Probe.law μ p)) :
      reverse hμ (multiplier hf z) = (c : ℂ) • multiplier hf (reverse hμ z) := by
    apply Lp.ext
    have hθ := Wick.timeMirror.preserving hμ
    have ha : Wick.reflectLp hμ f =ᵐ[(Probe.law μ p).toMeasure] f ∘ Wick.timeMirror.sample :=
      Lp.coeFn_compMeasurePreserving f hθ
    rw [he] at ha
    filter_upwards [reverse_ae hμ (multiplier hf z),
      hθ.quasiMeasurePreserving.ae_eq_comp (multiplier_ae hf z),
      ha.symm.trans (Lp.coeFn_smul c f), reverse_ae hμ z, multiplier_ae hf (reverse hμ z),
      Lp.coeFn_smul (c : ℂ) (multiplier hf (reverse hμ z))] with ω h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₂ h₃ h₄
    rw [h₁, Function.comp_apply, h₂, h₃, Complex.ofReal_mul, h₆, Pi.smul_apply, smul_eq_mul,
      h₅, h₄, mul_assoc]
  rw [segment_inner, segment_inner, ← (reverse hμ).inner_map_map, hh, reverse_receive,
    reverse_receive, inner_smul_right, inner_conj_symm, multiplier_symmetric]

end StressTensor.IsingIII.RealTime
end
