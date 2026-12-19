module

public import StressTensor.IsingIII.RealTime.Transverse.Line
import Mathlib.Tactic.Linarith

/-! One transverse continuation for every small shell on the actual
magnetic realization. The same half-plane germs work simultaneously for
every insertion strictly to the left of the first separating plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (e : Circle) (y : Place)
    {ξ η : GNS.space R} {m : TemperedField → ℝ} {α β r H K : ℝ}

theorem common_experiment (A : Tensor) (hH : 0 < H) (hK : 0 < K)
    (hr : 0 < r) (hd : 0 < β-α) (hy : height e (planar y) < α)
    (hξ : (M.identification (tangent h p ha) ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(α-r) < height (-e) z}) 2 (Probe.law μ p).toMeasure)
    (hη : (M.identification (tangent h p ha) η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | β+r < height e z}) 2 (Probe.law μ p).toMeasure)
    (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm {z | β+r < height e z}] m (Probe.law μ p).toMeasure) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip (β-α)) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ H → height e (planar y) + 2*ρ ≤ α →
        ∀ s : ℝ, F s = experiment D M y ξ η A m ρ H K s := by
  let u := min H ((α - height e (planar y))/2)
  have hu : 0 < u := lt_min hH (half_pos (sub_pos.mpr hy))
  have h₁ : u ≤ H := min_le_left _ _
  have h₂ : height e (planar y) + 2*u ≤ α := by
    linarith only [show u ≤ (α - height e (planar y))/2 from min_le_right _ _]
  obtain ⟨F,hF,hf⟩ := horizontal D M e y A H K hr hd hu h₂ hξ hη hm hl
  refine ⟨F,hF,?_⟩
  intro ρ hρ h₃ h₄ s
  obtain ⟨G,hG,hg⟩ := horizontal D M e y A H K hr hd hρ h₄ hξ hη hm hl
  refine Eq.trans (strip_unique hd hF hG (c := H) ?_
    (show (s : ℂ) ∈ strip (β-α) by simpa [strip] using hd)) (hg s)
  intro t ht
  rw [hf, hg, experiment_positive D M y ξ η hm A hH hK.le (hH.trans ht) hu
      (le_min (h₁.trans ht.le) h₁),
    experiment_positive D M y ξ η hm A hH hK.le (hH.trans ht) hρ (le_min (h₃.trans ht.le) h₃)]

/-- Equation (6) on the given magnetic GNS space. Both complex branches
and every admissible Euclidean shell determine this same function. -/
theorem realization (i j : Fin 3) (hH : 0 < H) (hK : 0 < K)
    (hr : 0 < r) (hd : 0 < β-α) (hy : height e (planar y) < α)
    (hξ : (M.identification (tangent h p ha) ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(α-r) < height (-e) z}) 2 (Probe.law μ p).toMeasure)
    (hη : (M.identification (tangent h p ha) η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | β+r < height e z}) 2 (Probe.law μ p).toMeasure)
    (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm {z | β+r < height e z}] m (Probe.law μ p).toMeasure) :
    ∃ F : ℂ → ℂ,
      Glued D M y i j (M.planeOp (tangent h p ha) 0 hm.op) ξ η hH K (β-α) F ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ H → height e (planar y) + 2*ρ ≤ α → ∀ s : ℝ,
        F s = conj (phase i j) * experiment D M y ξ η (component i j) m ρ H K s := by
  obtain ⟨F,hF,hf⟩ := common_experiment D M e y (component i j) hH hK hr hd hy hξ hη hm hl
  refine ⟨fun z => conj (phase i j) * F z, ?_,
    fun ρ hρ ha hb s => congrArg (conj (phase i j) * ·) (hf ρ hρ ha hb s)⟩
  have small (v : ℝ) (hv : 0 < v) :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ H ∧ height e (planar y) + 2*ρ ≤ α ∧ ρ ≤ v := by
    obtain ⟨ρ,hρ,h₀⟩ := exists_between (lt_min (lt_min hH hv) (half_pos (sub_pos.mpr hy)))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h₀
    exact ⟨ρ,hρ,(lt_min_iff.mp h₁).1.le,by linarith only [h₂],(lt_min_iff.mp h₁).2.le⟩
  apply glue _ _ _ _ _ _ _ _ hH (hF.const_mul _)
  · intro s hs
    obtain ⟨ρ,hρ,ha,hb,hc⟩ := small s hs
    rw [hf ρ hρ ha hb]
    exact phase_positive D M y ξ η hm i j hH hK.le hs hρ (le_min hc ha)
  · intro s hs hs₁ hs₂
    obtain ⟨ρ,hρ,ha,hb,hc⟩ := small _ (lt_min hs₂ hs)
    rw [hf ρ hρ ha hb]
    exact phase_negative D M y ξ η hm i j hs hs₁.le hs₂ hρ hc

theorem exists_glued (i j : Fin 3) (hH : 0 < H) (hK : 0 < K)
    (hr : 0 < r) (hd : 0 < β-α) (hy : height e (planar y) < α)
    (hξ : (M.identification (tangent h p ha) ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(α-r) < height (-e) z}) 2 (Probe.law μ p).toMeasure)
    (hη : (M.identification (tangent h p ha) η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | β+r < height e z}) 2 (Probe.law μ p).toMeasure)
    (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm {z | β+r < height e z}] m (Probe.law μ p).toMeasure) :
    ∃ F : ℂ → ℂ, Glued D M y i j (M.planeOp (tangent h p ha) 0 hm.op) ξ η hH K (β-α) F := by
  obtain ⟨F,hF,_⟩ := realization D M e y i j hH hK hr hd hy hξ hη hm hl
  exact ⟨F,hF⟩

theorem Glued.unique {D : Source h p ha} {M : Unit.Model μ R p} {y : Place}
    {i j : Fin 3} {B : GNS.space R →L[ℂ] GNS.space R} {hH : 0 < H} {d : ℝ}
    {F G : ℂ → ℂ} (hf : Glued D M y i j B ξ η hH K d F)
    (hg : Glued D M y i j B ξ η hH K d G) : Set.EqOn F G (strip d) := by
  intro w hw
  have hd : 0 < d := (abs_nonneg w.im).trans_lt hw
  refine strip_unique hd hf.hol hg.hol (c := 1) ?_ hw
  intro s hs
  exact (hf.positive one_pos (w := s) hs (by simpa using hd)).trans
    (hg.positive one_pos (w := s) hs (by simpa using hd)).symm

end StressTensor.IsingIII.RealTime.Transverse
end
