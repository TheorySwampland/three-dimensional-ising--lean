module

public import NonzeroQFT.TwoPointTubeMass
public import NonzeroQFT.SpectralJumpPacketCone
import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSWeightedLimit
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth

/-! The actual field pair at separation `d` gives the mass of the mollified joint
spectral law. The shifted spectral transform reads out the same mollified field law. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom NonzeroQFT
open scoped Topology

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Shrinking unit-mass probes placed at the positive half of a fixed separation
give finite positive laws for the same translates that define the mollified pair. -/
theorem IsProbeTangent.exists_mollifiedPair_packetMeasures {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (i : Fin 3) {d : ℝ} (hd : 0 < d) :
    let m := coordinateFieldMirror i
    let v : Point 2 := Pi.single i 1
    let transverse := coordinatePacketTransverse i
    ∃ r : ℕ → ℝ, ∃ hr : ∀ n, 0 < r n, (∀ n, r n ≤ d / 4) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ ρ : ℕ → FiniteMeasure (ℝ × P),
        (∀ n, (ρ n).toMeasure.support ⊆ coordinateSpectralCone) ∧
        (∀ n t, 0 ≤ t → ∀ y : P, packetEnergyFourier (ρ n) t y =
          (mixedMoment μ ![m.reflectTest (unitBumpTest 0 (r n) (hr n)),
            shiftProbe ((d + t) • v + transverse y) (unitBumpTest 0 (r n) (hr n))] : ℂ)) ∧
        (∀ n, (ρ n).toMeasure.real Set.univ = mixedMoment μ ![m.reflectTest (unitBumpTest 0 (r n) (hr n)),
          shiftProbe (d • v) (unitBumpTest 0 (r n) (hr n))]) := by
  intro m v transverse
  have hv : PacketNormal m v := coordinate_packetNormal i
  let w := (d / 2) • v
  have hwpos : 0 < m.level w := by
    rw [show w = (d / 2) • v by rfl, hv.level_smul]
    exact mul_pos (half_pos hd) hv.positive
  obtain ⟨s, hs, hside⟩ := m.exists_positive_center_radius (fun _ : Fin 1 => w) (fun _ => hwpos)
  let S := min s (d / 4)
  have hS : 0 < S := lt_min hs (by positivity)
  let r (n : ℕ) := S * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := mul_pos hS (by positivity)
  have hrs (n : ℕ) : r n ≤ S := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_of_le_one_right hS.le ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr hn)
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S
  let b (n : ℕ) := unitBumpTest 0 (r n) (hr n)
  let f (n : ℕ) (_ _ : Fin 1) : RealTest := shiftProbe w (b n)
  let c (_ : Fin 1) : ℂ := 1
  have hN (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hW := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hN
  have hM := ht.probeMomentsConverge (hW.uniformProbeMomentBounds ht.1.1)
  have hInv := translationInvariantMoments_of_tangent ν selectionProbe ht.1 hW hM
  have hf (n : ℕ) : ∀ (i j : Fin 1) (x : Point 2), m.level x ≤ 0 → f n i j x = 0 := by
    intro i j x hx
    by_contra hn
    have hb' : IsUnitBumpAt (f n i j) w (r n) := by
      simpa only [f, b, zero_add] using (isUnitBumpAt_unitBumpTest (0 : Point 2) (r n) (hr n)).shift w
    have hxs := hb'.support hn
    exact (not_lt_of_ge hx) (hside 0 x (Metric.closedBall_subset_closedBall
      ((hrs n).trans (min_le_left _ _)) hxs))
  have hfc (n : ℕ) (i j : Fin 1) : HasCompactSupport (f n i j : Point 2 → ℝ) := by
    have hb : IsUnitBumpAt (f n i j) w (r n) := by
      simpa only [f, b, zero_add] using (isUnitBumpAt_unitBumpTest (0 : Point 2) (r n) (hr n)).shift w
    exact hb.hasCompactSupport
  have hμ (n : ℕ) := exists_coordinate_halfSpace_joint_packet_measure_cone
    ν selectionProbe ht.1 hW hM i c (f n) (hfc n) (hf n)
  choose ρ hρ hrep using hμ
  have hpair (n : ℕ) (t : ℝ) (htime : 0 ≤ t) (y : P) :
      packetEnergyFourier (ρ n) t y =
        (mixedMoment μ ![m.reflectTest (unitBumpTest 0 (r n) (hr n)),
            shiftProbe ((d + t) • v + transverse y) (unitBumpTest 0 (r n) (hr n))] : ℂ) := by
    rw [hrep n t htime y, mirrorPolynomialPair_eq_sum μ (fun l g => (hM l g).1)]
    simp only [Fin.sum_univ_one, c, star_one, mul_one, one_mul]
    congr 1
    let G : Fin 2 → RealTest := Fin.append (fun _ : Fin 1 => m.reflectTest (f n 0 0))
      (fun _ : Fin 1 => shiftProbe (t • v + transverse y) (f n 0 0))
    change mixedMoment μ G = mixedMoment μ ![m.reflectTest (b n),
      shiftProbe ((d + t) • v + transverse y) (b n)]
    rw [← hInv 2 G w]
    congr 1
    funext i
    fin_cases i
    · change shiftProbe w (m.reflectTest (shiftProbe w (b n))) = m.reflectTest (b n)
      apply SchwartzMap.ext
      intro x
      simp only [shiftProbe_apply, FieldMirror.reflectTest_apply, map_sub]
      have hm : m.reflect w = -w := by simp [w, hv.reflected]
      rw [hm, sub_neg_eq_add, add_sub_cancel_right]
    · change shiftProbe w (shiftProbe (t • v + transverse y) (shiftProbe w (b n))) =
        shiftProbe ((d + t) • v + transverse y) (b n)
      rw [shiftProbe_shiftProbe, shiftProbe_shiftProbe]
      apply congrArg (fun u => shiftProbe u (b n))
      dsimp only [w]
      module
  refine ⟨r, hr, fun n => (hrs n).trans (min_le_right _ _), hr₀, ρ, hρ, hpair, ?_⟩
  intro n
  have hre := congrArg Complex.re (hpair n 0 le_rfl (0 : P))
  have h0 : packetEnergyFourier (ρ n) 0 0 = ((ρ n).toMeasure.real Set.univ : ℂ) := by
    simp [packetEnergyFourier, packetEnergyFourierKernel, Measure.real]
  rw [h0, Complex.ofReal_re, Complex.ofReal_re] at hre
  simpa only [add_zero, map_zero] using hre

end ConstructiveQFT.Model.Ising3D.ScalingLimit
