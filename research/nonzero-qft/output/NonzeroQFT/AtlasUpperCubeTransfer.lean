module

public import NonzeroQFT.AtlasUpperCubeFinite

/-! Transfer of periodic block estimates to the critical free susceptibility.

The covariance estimate is applied to an embedded centered cube. Its zero mode
can be made arbitrarily small below criticality before the two native limits.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set StatMech.FrontierA

/-- Vanishing of the periodic zero mode below a threshold gives a uniform
reciprocal-side-length estimate for the free block at every subcritical temperature. -/
theorem exists_subcritical_freeBlockAverage_le_of_torus_block {βc : ℝ}
    (hdom : ∀ β : ℝ, 0 ≤ β → ∀ n k : ℕ, 2 * (n + 1) < isingDyadicSide k →
      ∀ x ∈ box n, freeBoxPairKernel β n x ≤
        isingTorusTwoPoint (d := 3) β 0 (torusBoxMap k x))
    (hzero : ∀ β : ℝ, 0 < β → β < βc → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop,
        (finiteTorusFourierCoeff
          (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z) 0).re /
            Fintype.card (IsingDyadicTorus 3 k) < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β → β < βc →
      ∀ r : ℕ, 0 < r → freeBlockAverage β (box (2 * r)) ≤
        (C / (4 * (r : ℝ) + 1)) / β := by
  classical
  obtain ⟨C, hC, htorus⟩ := exists_torusBlockTwoPoint_le_of_cube_card
  refine ⟨C, hC, fun β hβ hlt r hr => ?_⟩
  let m := 4 * r + 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  apply le_of_tendsto (tendsto_freeBoxBlockAverage_atTop hβ.le (box (2 * r)))
  filter_upwards [eventually_ge_atTop m] with n hn
  apply le_of_forall_pos_le_add
  intro ε hε
  have hside : ∀ᶠ k in atTop, 2 * (n + 1) < isingDyadicSide k := by
    have hlim : Tendsto isingDyadicSide atTop atTop := by
      unfold isingDyadicSide
      rw [Filter.tendsto_add_atTop_iff_nat]
      exact tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
    exact hlim.eventually_gt_atTop _
  obtain ⟨k, hkSide, hkZero⟩ := (hside.and (hzero β hβ hlt ε hε)).exists
  have h4r : 4 * r ≤ n := by dsimp [m] at hn; omega
  let B := (box (2 * r)).image (torusBoxMap k)
  have hinj := torusUpperCubeMap_injOn h4r hkSide
  have hmR : (m : ℝ) = 4 * (r : ℝ) + 1 := by dsimp [m]; push_cast; rfl
  have hcard : B.card = m ^ 3 := by
    change ((box (2 * r)).image (torusBoxMap k)).card = m ^ 3
    rw [Finset.card_image_iff.mpr hinj]
    have hcardR : ((box (2 * r)).card : ℝ) = (m : ℝ) ^ 3 := by
      rw [box_card_cast, hmR]
      push_cast
      ring
    exact_mod_cast hcardR
  have hB := htorus β hβ k m B hm (by omega) hcard
  rw [hmR] at hB
  have hbox := freeBoxBlockAverage_le_torusBlock h4r hkSide (hdom β hβ.le n k hkSide)
  exact hbox.trans <| hB.trans (by linarith only [hkZero])

/-- Quadratic critical susceptibility from the periodic block estimate and
the finite free-to-periodic pair comparison. -/
theorem boxSusceptibility_le_quadratic_of_atlas_block (ν : CriticalState)
    (hβpos : 0 < criticalBeta)
    (hdom : ∀ β : ℝ, 0 ≤ β → ∀ n k : ℕ, 2 * (n + 1) < isingDyadicSide k →
      ∀ x ∈ box n, freeBoxPairKernel β n x ≤
        isingTorusTwoPoint (d := 3) β 0 (torusBoxMap k x))
    (hzero : ∀ β : ℝ, 0 < β → β < criticalBeta → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop,
        (finiteTorusFourierCoeff
          (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z) 0).re /
            Fintype.card (IsingDyadicTorus 3 k) < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → boxSusceptibility ν r ≤ C * (r : ℝ) ^ 2 := by
  obtain ⟨C, hC, hsub⟩ := exists_subcritical_freeBlockAverage_le_of_torus_block hdom hzero
  refine ⟨200 * (C / criticalBeta), by positivity, ?_⟩
  apply boxSusceptibility_le_quadratic_of_block_average ν (by positivity)
  intro r hr
  have hB := freeBlockAverage_le_of_subcritical hβpos (box (2 * r))
    (H := C / (4 * (r : ℝ) + 1)) (fun β h => hsub β h.1 h.2 r hr)
  exact hB.trans_eq (by ring)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
