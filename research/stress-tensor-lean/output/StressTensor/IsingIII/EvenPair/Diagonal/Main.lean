module

public import StressTensor.IsingIII.EvenPair.Diagonal.Leg
public import StressTensor.IsingIII.EvenPair.Finite.Basic
public import StressTensor.IsingIII.EvenPair.Reflection

/-! A simultaneous change of scale and center acts isometrically on
the two translated bulk readings. Reflection fixes the center on the
initial plane. The resulting paired values control complex coefficients
without requiring injectivity of the single insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open RadialSpin.Odd (insertAt insert_place insert_inside)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

/-- The common center and the positive measuring height disappear from
the weighted pairing, even for two different real degrees. -/
theorem leg_normalized_inner (d e : ℝ) (u v : Space (Probe.law μ p))
    (X : Plane.Place) {t : ℝ} (ht : 0 < t) :
    ⟪t^d • realWave M hμ t (leg hμ hs d u X (t/4)),
      t^e • realWave M hμ t (leg hμ hs e v X (t/4))⟫_ℂ =
    (⟪insertAt hμ hs d u (-Diamond.time) (1/4),
      reflectLp hμ (axis 0) (insertAt hμ hs e v (-Diamond.time) (1/4))⟫_ℝ : ℂ) := by
  have hfix : (mirror (axis 0)).motion (Plane.join 0 X) = Plane.join 0 X := by
    funext i
    rw [mirror_axis]
    split
    · subst i
      rw [Plane.join_zero, neg_zero]
    · rfl
  rw [← map_smul, ← map_smul, realWave_inner M hμ
    (Submodule.smul_mem _ (t^d) (leg_below hμ hs d u X ht))
    (Submodule.smul_mem _ (t^e) (leg_below hμ hs e v X ht))]
  rw [map_smul, map_smul, leg_normalize hμ hs d u X ht, leg_normalize hμ hs e v X ht,
    reflectLp_place, hfix, (place hμ hs (Plane.join 0 X) t).inner_map_map]

theorem singleWave_diagonal (X Y : Plane.Place) {t s : ℝ} (ht : 0 < t) (hs' : 0 < s)
    (b c : level hs (2*Δ)) :
    ⟪t^(2*Δ) • singleWave M hμ hs X b t, t^(2*Δ) • singleWave M hμ hs X c t⟫_ℂ =
      ⟪s^(2*Δ) • singleWave M hμ hs Y b s, s^(2*Δ) • singleWave M hμ hs Y c s⟫_ℂ :=
  (leg_normalized_inner M hμ hs (2*Δ) (2*Δ) b.val c.val X ht).trans
    (leg_normalized_inner M hμ hs (2*Δ) (2*Δ) b.val c.val Y hs').symm

/-- The Gram form of the normalized complex single-end waves is constant. -/
theorem complexSingle_diagonal (X Y : Plane.Place) {t s : ℝ} (ht : 0 < t) (hs' : 0 < s)
    (b c : level hs (2*Δ) × level hs (2*Δ)) :
    ⟪t^(2*Δ) • complexSingle M hμ hs X b t, t^(2*Δ) • complexSingle M hμ hs X c t⟫_ℂ =
      ⟪s^(2*Δ) • complexSingle M hμ hs Y b s, s^(2*Δ) • complexSingle M hμ hs Y c s⟫_ℂ := by
  have he (Z : Plane.Place) (a : level hs (2*Δ) × level hs (2*Δ)) (r : ℝ) :
      complexSingle M hμ hs Z a r =
        singleWave M hμ hs Z a.1 r + Complex.I • singleWave M hμ hs Z a.2 r := rfl
  simp only [he, smul_add, smul_comm (M := ℝ) (N := ℂ), inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, singleWave_diagonal M hμ hs X Y ht hs']

/-- A vanishing short-time diagonal annihilates the wave at all positive times. -/
theorem complexSingle_zero_of_decays (X : Plane.Place) (b : level hs (2*Δ) × level hs (2*Δ))
    (hd : Finite.Decays (fun t : ℝ => t^(2*Δ))
      (complexSingle M hμ hs X b) (complexSingle M hμ hs X b)) :
    ∀ t, 0 < t → complexSingle M hμ hs X b t = 0 := by
  intro t ht
  have he : ⟪t^(2*Δ) • complexSingle M hμ hs X b t,
      t^(2*Δ) • complexSingle M hμ hs X b t⟫_ℂ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hd
    filter_upwards [self_mem_nhdsWithin] with s (hs' : 0 < s)
    exact complexSingle_diagonal M hμ hs X X ht hs' b b
  exact (smul_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp he)).resolve_left
    (Real.rpow_pos_of_pos ht _).ne'

#check @leg_normalized_inner
#print axioms leg_normalized_inner
#check @singleWave_diagonal
#print axioms singleWave_diagonal
#check @complexSingle_diagonal
#print axioms complexSingle_diagonal
#check @complexSingle_zero_of_decays
#print axioms complexSingle_zero_of_decays

end StressTensor.IsingIII.EvenPair
end
