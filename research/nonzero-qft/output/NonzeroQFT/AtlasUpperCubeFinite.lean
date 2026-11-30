module

public import NonzeroQFT.AtlasUpperCubeLimit
public import NonzeroQFT.TorusBoxConditionalInjectivity
public import Code.FrontierA.IsingTorusBlockQuantitative

/-! Finite pair sums and normalized Green bounds for centered cube blocks. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.FrontierA

private theorem box_mem_of_double_radius {r n : ℕ} (hn : 4 * r ≤ n)
    {a b : Site} (ha : a ∈ box (2 * r)) (hb : b ∈ box (2 * r)) :
    b - a ∈ box n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply] at ha hb ⊢
  intro i
  have hna : (4 * (r : ℤ)) ≤ (n : ℤ) := by exact_mod_cast hn
  have hai := ha i
  have hbi := hb i
  push_cast at hai hbi
  omega

private theorem torusSite_sub (k : ℕ) (a b : Site) :
    torusBoxMap k (b - a) = torusBoxMap k b - torusBoxMap k a := by
  funext i
  exact Int.cast_sub (b i) (a i)

/-- The centered test cube embeds injectively in the periodic lattice. -/
theorem torusUpperCubeMap_injOn {r n k : ℕ} (hn : 4 * r ≤ n)
    (hside : 2 * (n + 1) < isingDyadicSide k) :
    Set.InjOn (torusBoxMap k) (box (2 * r) : Set Site) := by
  unfold isingDyadicSide at hside
  exact torusMap_injectiveOn_box (2 * r) k (by omega)

/-- A compatible pointwise comparison on the larger box bounds the full normalized
pair sum after embedding the test block in the torus. -/
theorem freeBoxBlockAverage_le_torusBlock {β : ℝ} {r n k : ℕ} (hn : 4 * r ≤ n)
    (hside : 2 * (n + 1) < isingDyadicSide k)
    (hpoint : ∀ x ∈ box n, freeBoxPairKernel β n x ≤
      isingTorusTwoPoint (d := 3) β 0 (torusBoxMap k x)) :
    freeBoxBlockAverage β n (box (2 * r)) ≤
      finiteTorusBlockDifferenceAverage
        (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z)
        ((box (2 * r)).image (torusBoxMap k)) := by
  classical
  have hinj := torusUpperCubeMap_injOn hn hside
  rw [finiteTorusBlockDifferenceAverage, Finset.card_image_iff.mpr hinj, Finset.sum_image hinj]
  unfold freeBoxBlockAverage
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.sum_image hinj]
  apply Finset.sum_le_sum
  intro b hb
  rw [← torusSite_sub]
  exact hpoint (b - a) (box_mem_of_double_radius hn ha hb)

private theorem torusBlockGreen_le_of_cube_card {C : ℝ} (hC : 0 ≤ C)
    {k m : ℕ} {B : Finset (IsingDyadicTorus 3 k)} (hm : 2 ≤ m)
    (hside : m ≤ isingDyadicSide k) (hcard : B.card = m ^ 3)
    (hbound : ∀ M : ℕ, 1 ≤ M → M ≤ isingDyadicSide k / 2 →
      finiteTorusBlockDifferenceAverage
          (finiteTorusZeroModeGreen (isingTorusCharacterDispersion (d := 3) (k := k))) B ≤
        C * ((M : ℝ) / isingDyadicSide k) +
          (isingDyadicSide k : ℝ) ^ 2 / (16 * ((M + 1 : ℕ) : ℝ) ^ 2 * B.card)) :
    finiteTorusBlockDifferenceAverage
      (finiteTorusZeroModeGreen (isingTorusCharacterDispersion (d := 3) (k := k))) B ≤
      (C + 1) / (m : ℝ) := by
  let L := isingDyadicSide k
  let M := L / m
  have hmp : 0 < m := by omega
  have hL : (0 : ℝ) < L := by exact_mod_cast isingDyadicSide_pos k
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmp
  have hM : 1 ≤ M := (Nat.one_le_div_iff hmp).2 hside
  have hMhalf : M ≤ L / 2 := Nat.div_le_div_left hm (by decide)
  have hratio : (M : ℝ) / L ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hL hmR, one_mul]
    exact_mod_cast (Nat.div_mul_le_self L m)
  have hLupper : (L : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * m := by
    have hNat : L < (M + 1) * m :=
      (Nat.div_lt_iff_lt_mul hmp).1 (Nat.lt_succ_self M)
    exact_mod_cast hNat.le
  have hsquare := pow_le_pow_left₀ hL.le hLupper 2
  have htop : (L : ℝ) ^ 2 / (16 * ((M + 1 : ℕ) : ℝ) ^ 2 * (B.card : ℝ)) ≤ 1 / m := by
    rw [hcard, Nat.cast_pow]
    apply (div_le_div_iff₀ (by positivity) hmR).mpr
    rw [one_mul]
    calc
      (L : ℝ) ^ 2 * m ≤ ((((M + 1 : ℕ) : ℝ) * m) ^ 2) * m :=
        mul_le_mul_of_nonneg_right hsquare hmR.le
      _ = ((M + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
      _ ≤ 16 * ((M + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  calc
    _ ≤ C * ((M : ℝ) / L) +
          (L : ℝ) ^ 2 / (16 * ((M + 1 : ℕ) : ℝ) ^ 2 * B.card) := hbound M hM hMhalf
    _ ≤ C * (1 / (m : ℝ)) + 1 / (m : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hratio hC) htop
    _ = (C + 1) / (m : ℝ) := by ring

/-- In dimension three, the two-point block average is bounded by the torus
zero mode and a multiple of the reciprocal cube side. -/
theorem exists_torusBlockTwoPoint_le_of_cube_card :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ), 0 < β →
      ∀ (k m : ℕ) (B : Finset (IsingDyadicTorus 3 k)),
        2 ≤ m → m ≤ isingDyadicSide k → B.card = m ^ 3 →
      finiteTorusBlockDifferenceAverage
          (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z) B ≤
        (finiteTorusFourierCoeff
          (fun z : IsingDyadicTorus 3 k => isingTorusTwoPoint β 0 z) 0).re /
            Fintype.card (IsingDyadicTorus 3 k) + (C / (m : ℝ)) / β := by
  obtain ⟨C, hC, hGreen⟩ := exists_finiteTorusBlockDifferenceAverage_zeroModeGreen_le_power
    (d := 3) (by decide)
  refine ⟨C + 1, by positivity, fun β hβ k m B hm hside hcard => ?_⟩
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have h := torusBlockGreen_le_of_cube_card hC.le hm hside hcard
    (fun M hM hMhalf => by simpa using hGreen k B hB M hM hMhalf)
  refine (isingTorusTwoPoint_blockDifferenceAverage_le_green β hβ B hB).trans ?_
  rw [show ((C + 1) / (m : ℝ)) / β = (1 / β) * ((C + 1) / (m : ℝ)) by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / β)) _

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
