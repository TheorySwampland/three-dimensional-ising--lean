module

public import StressTensor.IsingIII.RealTime.Smear

/-! A point matrix transported in real time. The estimates are uniform
in spacetime and the double series is absolutely convergent on both
smooth arguments. The same matrix may be read between damped vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2}

namespace PointMatrix

variable (P : PointMatrix R) {ξ η : GNS.space R}

def term (ξ η : GNS.space R) (p : ℕ × ℕ) (q : Place × ℝ) : ℂ :=
  ⟪(evolution R).U (-q.2) (project R p.1 ξ),
    P.block q.1 p.1 p.2 ((evolution R).U (-q.2) (project R p.2 η))⟫_ℂ

def wave (ξ η : GNS.space R) (q : Place × ℝ) := ∑' p, P.term ξ η p q

def envelope (ξ η : GNS.space R) (p : ℕ × ℕ) :=
  P.cost * (tailWeight ξ p.1 * tailWeight η p.2)

theorem term_eq (ξ η : GNS.space R) (p : ℕ × ℕ) (q : Place × ℝ) :
    P.term ξ η p q = ⟪(evolution R).U (-q.2) ξ,
      P.block q.1 p.1 p.2 ((evolution R).U (-q.2) η)⟫_ℂ := by
  unfold term project
  rw [← Band.proj_time (evolution R) p.1 (-q.2) ξ,
    ← Band.proj_time (evolution R) p.2 (-q.2) η, Band.proj_inner, P.input, P.output]

theorem term_bound (ξ η : GNS.space R) (p : ℕ × ℕ) (q : Place × ℝ) :
    ‖P.term ξ η p q‖ ≤ P.envelope ξ η p := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_group]
  refine (mul_le_mul_of_nonneg_left
    ((P.block q.1 p.1 p.2).le_of_opNorm_le (P.bound _ _ _) _) (norm_nonneg _)).trans ?_
  rw [norm_group]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (growth_le _ _) P.nonneg) (norm_nonneg _))
      (norm_nonneg _)).trans_eq ?_
  unfold envelope tailWeight
  ring

theorem term_continuous (ξ η : GNS.space R) (p : ℕ × ℕ) : Continuous (P.term ξ η p) := by
  have hc (m : ℕ) (x : GNS.space R) :
      Continuous (fun q : Place × ℝ => (evolution R).U (-q.2) (project R m x)) :=
    ((evolution R).continuous _).comp continuous_snd.neg
  exact (hc p.1 ξ).inner ((Oscillation.strong_apply (fun y => P.block y p.1 p.2)
    (P.continuous p.1 p.2) (fun y => P.bound y _ _)).comp (continuous_fst.prodMk (hc p.2 η)))

theorem envelope_summable (hx : Smooth R ξ) (hy : Smooth R η) :
    Summable (P.envelope ξ η) :=
  ((tailWeight_summable hx).mul_of_nonneg (tailWeight_summable hy)
    (tailWeight_nonneg ξ) (tailWeight_nonneg η)).mul_left _

theorem term_summable (hx : Smooth R ξ) (hy : Smooth R η) (q : Place × ℝ) :
    Summable (fun p => ‖P.term ξ η p q‖) :=
  (P.envelope_summable hx hy).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => P.term_bound ξ η p q)

theorem wave_continuous (hx : Smooth R ξ) (hy : Smooth R η) : Continuous (P.wave ξ η) :=
  continuous_tsum (P.term_continuous ξ η) (P.envelope_summable hx hy) (P.term_bound ξ η)

theorem wave_bound (hx : Smooth R ξ) (hy : Smooth R η) (q : Place × ℝ) :
    ‖P.wave ξ η q‖ ≤ ∑' p, P.envelope ξ η p := by
  have ht := P.term_summable hx hy q
  exact (norm_tsum_le_tsum_norm ht).trans
    (ht.tsum_le_tsum (fun p => P.term_bound _ _ p q) (P.envelope_summable hx hy))

/-- A heat compression of the matrix, tested on the physical bands. -/
def Compression (s t : ℝ) (A : Place → GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∀ y m n ξ η, ⟪(timeHeat R).T s ξ, P.block y m n ((timeHeat R).T t η)⟫_ℂ =
    ⟪project R m ξ, A y (project R n η)⟫_ℂ

theorem wave_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (A : Place → GNS.space R →L[ℂ] GNS.space R) (he : P.Compression s t A)
    (ξ η : GNS.space R) (q : Place × ℝ) :
    P.wave ((timeHeat R).T s ξ) ((timeHeat R).T t η) q =
      ⟪(evolution R).U (-q.2) ξ, A q.1 ((evolution R).U (-q.2) η)⟫_ℂ := by
  have hx : Smooth R ((timeHeat R).T s ξ) := smooth_heat (spectrum R) hs ξ
  have hy : Smooth R ((timeHeat R).T t η) := smooth_heat (spectrum R) ht η
  have hh : Summable (fun p => P.term ((timeHeat R).T s ξ) ((timeHeat R).T t η) p q) :=
    (P.term_summable hx hy q).of_norm
  have hc {u : ℝ} (hu : 0 < u) (z : GNS.space R) :
      (evolution R).U (-q.2) ((timeHeat R).T u z) =
        (timeHeat R).T u ((evolution R).U (-q.2) z) :=
    ((timeHeat R).commute u hu.le _ z).symm
  rw [wave, hh.tsum_prod]
  unfold Compression at he
  simp_rw [P.term_eq, hc hs, hc ht, he]
  have h₁ := ((innerSL ℂ).flip (A q.1 ((evolution R).U (-q.2) η))).hasSum
    (Band.hasSum_proj (spectrum R) ((evolution R).U (-q.2) ξ))
  refine Eq.trans ?_ h₁.tsum_eq
  apply tsum_congr
  intro m
  exact ((innerSL ℂ (project R m ((evolution R).U (-q.2) ξ))).hasSum
    ((A q.1).hasSum (Band.hasSum_proj (spectrum R) ((evolution R).U (-q.2) η)))).tsum_eq

end PointMatrix

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3)

theorem wave_point (ξ η : GNS.space R) (q : Place × ℝ) :
    (D.matrix M i j).wave ξ η q =
      D.point M q.1 i j ((evolution R).U (-q.2) ξ) ((evolution R).U (-q.2) η) :=
  tsum_congr fun p => (D.matrix M i j).term_eq ξ η p q

theorem compression {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (D.matrix M i j).Compression s t (fun y => D.gap M y i j hs ht) :=
  fun y m n => D.block_heat M y i j m n hs ht

end Source
end StressTensor.IsingIII.RealTime
end
