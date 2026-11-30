module

public import NonzeroQFT.SelectionInput
public import NonzeroQFT.SelectionMoment

/-! The variance of the fixed probe at inverse integer mesh is bounded by the box susceptibility. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped BigOperators

private theorem selectionProbe_sum_bounds {N : ℕ} (hN : 0 < N)
    (G : Site → ℝ) (hG : ∀ x, 0 ≤ G x) (hG₀ : G 0 = 1) :
    let B := box (N / 2)
    let w := fun x => selectionProbe.test (latticePoint (N : ℝ)⁻¹ x)
    let E := ∑ x ∈ B, ∑ y ∈ B, w x * w y * G (y - x)
    0 < E ∧ E ≤ 27 * (N : ℝ)^3 * ∑ z ∈ box N, G z := by
  classical
  dsimp only
  let B := box (N / 2)
  let w := fun x => selectionProbe.test (latticePoint (N : ℝ)⁻¹ x)
  let K := fun (x y : Site) => w x * w y * G (y - x)
  change 0 < ∑ x ∈ B, ∑ y ∈ B, K x y ∧ _
  have hn (x y : Site) : 0 ≤ K x y :=
    mul_nonneg (mul_nonneg (selectionProbe.nonnegative _) (selectionProbe.nonnegative _)) (hG _)
  have h0 : (0 : Site) ∈ B := by simp [B, box, Fintype.mem_piFinset]; omega
  have hK0 : K 0 0 = 1 := by
    have hp : latticePoint (N : ℝ)⁻¹ 0 = 0 := by ext i; simp [latticePoint]
    simp [K, w, hp, hG₀]
  constructor
  · calc
      0 < K 0 0 := by rw [hK0]; norm_num
      _ ≤ ∑ y ∈ B, K 0 y := Finset.single_le_sum (fun y _ => hn 0 y) h0
      _ ≤ ∑ x ∈ B, ∑ y ∈ B, K x y :=
        Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => hn x y)) h0
  · have hdiff {x y : Site} (hx : x ∈ B) (hy : y ∈ B) : y - x ∈ box N := by
      simp only [B, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy ⊢
      intro i
      have hi := hx i
      have hj := hy i
      change -(N : ℤ) ≤ y i - x i ∧ y i - x i ≤ (N : ℤ)
      omega
    have hrow (x : Site) (hx : x ∈ B) : (∑ y ∈ B, K x y) ≤ ∑ z ∈ box N, G z := by
      calc
        _ ≤ ∑ y ∈ B, G (y - x) := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_of_le_one_left (hG _)
          calc
            w x * w y ≤ 1 * w y :=
              mul_le_mul_of_nonneg_right (selectionProbe_le_one _) (selectionProbe.nonnegative _)
            _ ≤ 1 := by simpa using selectionProbe_le_one (latticePoint (N : ℝ)⁻¹ y)
        _ = ∑ z ∈ B.image (fun y => y - x), G z := by
          rw [Finset.sum_image]
          exact fun _ _ _ _ h => by simpa using h
        _ ≤ ∑ z ∈ box N, G z := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hG z)
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact hdiff hx hy
    have hcard : (B.card : ℝ) ≤ 27 * (N : ℝ)^3 := by
      let k := N / 2
      have hi : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2*k+1 := by
        rw [Int.card_Icc]
        omega
      have hb : B.card = (2*k+1)^3 := by
        change (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(k : ℤ)) (k : ℤ))).card = _
        simp [hi]
      have h : 2*k+1 ≤ 3*N := by dsimp [k]; omega
      have hr : ((2*k+1 : ℕ) : ℝ) ≤ 3*(N : ℝ) := by exact_mod_cast h
      rw [hb, Nat.cast_pow]
      calc
        _ ≤ (3*(N : ℝ))^3 := by gcongr
        _ = _ := by ring
    calc
      (∑ x ∈ B, ∑ y ∈ B, K x y) ≤ ∑ _x ∈ B, ∑ z ∈ box N, G z :=
        Finset.sum_le_sum hrow
      _ = (B.card : ℝ) * ∑ z ∈ box N, G z := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun z _ => hG z)

/-- The origin term gives strict positivity. The total contribution is bounded by the
number of possible base sites times the susceptibility of the displacement box. -/
theorem SelectionInput.selectionProbe_variance {ν : CriticalState} (s : SelectionInput ν)
    (N : ℕ) (hN : 0 < N) (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹) :
    0 < normalization ν selectionProbe (N : ℝ)⁻¹ ∧
      normalization ν selectionProbe (N : ℝ)⁻¹ ^ 2 ≤
        27 * ((N : ℝ)⁻¹)^3 * boxSusceptibility ν N := by
  let a := (N : ℝ)⁻¹
  let B := box (N / 2)
  let w := fun x => selectionProbe.test (latticePoint a x)
  let E := ∑ x ∈ B, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x)
  have hs : ∀ x ∉ B, selectionProbe.test (latticePoint a x) = 0 :=
    fun x hx => not_ne_iff.mp fun h => hx (selectionProbe_lattice_support N hN x h)
  have he : (∫ σ, (rawMagnetization a σ selectionProbe.test)^2 ∂ν.val.toMeasure) = a^6 * E := by
    simpa only [pow_two] using
      integral_rawMagnetization_mul_eq_sum hm (spinCorrelation ν) s.correlate B B hs hs
  obtain ⟨hEpos, hEbound⟩ : 0 < E ∧ E ≤ 27 * (N : ℝ)^3 * boxSusceptibility ν N :=
    selectionProbe_sum_bounds hN _ s.nonneg (spinCorrelation_zero ν)
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have htot : 0 < a^6 * E := mul_pos (pow_pos ha _) hEpos
  change 0 < Real.sqrt _ ∧ (Real.sqrt _)^2 ≤ _
  rw [he, Real.sq_sqrt htot.le]
  refine ⟨Real.sqrt_pos.mpr htot, ?_⟩
  calc
    a^6 * E ≤ a^6 * (27 * (N : ℝ)^3 * boxSusceptibility ν N) :=
      mul_le_mul_of_nonneg_left hEbound (pow_nonneg ha.le _)
    _ = _ := by dsimp [a]; field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
